import IxCCAiur.FixedIxvmLink
import IxCCAiur.GlLimbPrimProof
import IxCCAiur.CertifiedGuardedBlake3

/-! # Certified Soundness Proof for the Fixed-`IxVM` Verifying-Key Table Linker

Proves end-to-end soundness of `IxCCAiur.FixedIxvmLink` under standard axioms only
(`[propext, Classical.choice, Quot.sound]`):

1. **Prepared-World Static Table Contracts (`FixedIxvmContracts`)**:
   - `FixedIxvmContracts.ofCheck`: `FixedIxvmLink.checkFixedIxvmWorld s tbl = true` implies every
     `FixedIxvmKey::get_<stem>(idx)` call returns the exact canonical row `tbl[idx.val]` without
     modifying the heap (proved symbolically via `Aiur.lookupMap_spec`).
   - `FixedIxvmContracts.unfusedWorldExcept`: transfers `FixedIxvmContracts` into the masked
     reference world `InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns`.
2. **Operational Contracts for `fixedIxvmOpBody`**:
   - Proves exact evaluation of `FixedIxvmLink.buildCtorFromRow` (handling arbitrary field vs.
     `KernelPrim::Limbs` mixes via `GlLimbPrimProof.fastEncodeVar_world`, and both unboxed and
     pointer-boxed target enums) and all 9 `fixed_ixvm.*` lowered bodies (`scalar`, `struct`, and
     10-arm `SysNode`).
3. **Generic Concrete FIR Encoding & `List.get?` Simulation**:
   - Encodes `FlatFixedTables` as a concrete `Fir.Val` (`encodeFirFixedKeyBox`).
   - One generic list-lookup FIR checker (`checkListLookupFir`) + accessor checker
     (`checkFkAccessorFir`) discharging `Fir.evalCall P (idx + 2) g [vFkBox, .lit (.nat idx)] = .ok elem`
     for all 9 `fixed_ixvm.*` accessors in `FixedIxvmPure.lean`.
4. **Interprocedural `FixedKeyBox` `CallGuard` (`fixedKeyCallGuard`)**:
   - Decidable FIR parametricity check (`checkFkParametricFir`) proving that when the entry
     receives `vFkBox`, every call to any of the 9 `fixed_ixvm.*` functions receives
     `vs[0] = vFkBox`.
5. **Opaque-Pointer Heap Relocation (`evalFn_replace_opaque_ptr`)**:
   - Decidable Aiur check (`checkNoFkLoad`) proving that `FixedKeyBox` pointers are never loaded
     or inspected in non-bound functions, lifting a runtime evaluation with `&Prog::D_FixedKeyBox::Nil`
     to an evaluation with `&vFkBox` on an extended heap where unmodified `BTVR` holds.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IxCC.AiurBackend.FixedIxvmLinkProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open Backward (EvalFnN EvalExprN EvalArgsN)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Transfer (Agree)
open CompressionIntrinsicsProof (GLF)
open NativeGlBytesProof (byteNames)
open KernelPrimSpec (RepLimbs RepLimbsC KernelPrimWorld KernelPrimContracts repLimbs_mono)
open GlLimbPrimProof (fastEncodeVar_world)
open Lower (Fn qualified qualifyName qualifyExprF funName ctorNameOf natLimit vE letE callE matchE)
open TypedRep (dataQName)
open BigNatLower (BigNatPlan BigRep limbsTy)
open BigNatWholeProof (BTVR BTVRs BTVRDataFields bigFast bigDataFieldRep bigDataFieldNeedsPtr
  paramBigReps retBigRep BTVR_nat_inv BTVR_w8_inv BTVR_bigNat_inv)
open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Rhs Alt Env)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert ValsOk)
open IxCC.Key (CtorKey)
open FixedIxvmLink
open private Gadgets.evalFn_map_inv from IxCCAiur.Gadgets

/-! ## Section 1: Prepared-World Static Table Contracts (`FixedIxvmContracts`) -/

private theorem zmod_val_natCast_of_lt {n : Nat} (h : n < FieldLower.goldilocksModulus) :
    ((n : GLF)).val = n := by
  change (n : ZMod FieldLower.goldilocksModulus).val = n
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

private theorem flatFixedTables_rowCount_lt {tbl : FlatFixedTables}
    (hwf : tbl.isWellFormed = true) (op : FixedIxvmOp) :
    op.rowCount tbl < FieldLower.goldilocksModulus := by
  unfold FlatFixedTables.isWellFormed at hwf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hwf
  obtain ⟨hMetaLen, _, hNodesLen, _, _, hIdsLen, _, hLkLen, _, hCircLen, _, _, hTlimbLen, _,
    hPrepLen, _, _, hWtLen, _, hRomLen, _⟩ := hwf
  cases op with
  | metaVal => dsimp [FixedIxvmOp.rowCount]; rw [hMetaLen]; decide
  | node => exact hNodesLen
  | id => exact hIdsLen
  | lookup => exact hLkLen
  | circuit => exact hCircLen
  | tlimb => exact hTlimbLen
  | prepCap =>
    dsimp [FixedIxvmOp.rowCount]
    rcases hPrepLen with h0 | h4
    · rw [h0]; decide
    · rw [h4]; decide
  | weight => dsimp [FixedIxvmOp.rowCount]; rw [hWtLen]; exact hCircLen
  | romWidth => exact hRomLen

private theorem flatFixedTables_valueRows_length {tbl : FlatFixedTables} (op : FixedIxvmOp) :
    (op.valueRowsConst GLF tbl).length = op.rowCount tbl := by
  cases op <;> simp [FixedIxvmOp.valueRowsConst, FixedIxvmOp.rowCount]

private theorem flatMap_singleton_getElem? {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : Nat), (l.flatMap fun a => [f a])[i]? = l[i]?.map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: tl, i + 1 => flatMap_singleton_getElem? f tl i

private theorem indexRowsConst_getElem? (n i : Nat) (hi : i < n) :
    (indexRowsConst GLF n)[i]? = some (Value.tuple [Value.field (i : GLF)]) := by
  unfold indexRowsConst
  change (List.map (fun x : GLF => (Value.tuple [Value.field x] : Aiur.Constant GLF))
      (List.flatMap (fun a : Nat => [(a : GLF)]) (List.range n)))[i]? = _
  rw [List.getElem?_map, flatMap_singleton_getElem?, List.getElem?_range hi]
  rfl

private theorem mem_zip_indexRows_inv {n : Nat} {ys : List (Aiur.Constant GLF)}
    (hn : n < FieldLower.goldilocksModulus)
    (hlen : ys.length = n) {idx : GLF} {row : Aiur.Constant GLF}
    (hmem : (Value.tuple [Value.field idx], row) ∈ (indexRowsConst GLF n).zip ys) :
    idx.val < n ∧ ys[idx.val]? = some row := by
  obtain ⟨i, hi, hpair⟩ := List.mem_iff_getElem.mp hmem
  have hlen1 : (indexRowsConst GLF n).length = n := by simp [indexRowsConst]
  have hiN : i < n := by
    rw [List.length_zip, hlen1, hlen, Nat.min_self] at hi
    exact hi
  rw [List.getElem_zip] at hpair
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨hkey, hval⟩ := hpair
  have hkSome : (indexRowsConst GLF n)[i]? = some (Value.tuple [Value.field idx]) := by
    rw [List.getElem?_eq_getElem (by rw [hlen1]; exact hiN), hkey]
  have hkEq := (indexRowsConst_getElem? n i hiN).symm.trans hkSome
  simp only [Option.some.injEq, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at hkEq
  have hival : idx.val = i := by
    rw [← hkEq]
    exact zmod_val_natCast_of_lt (Nat.lt_trans hiN hn)
  rw [hival]
  refine ⟨hiN, ?_⟩
  rw [List.getElem?_eq_getElem (by omega), hval]

private theorem qGetterName_noDollar (op : FixedIxvmOp) :
    op.qGetterName.toList.head? ≠ some '$' := by
  cases op <;> decide

private theorem qGetterName_nonProg (op : FixedIxvmOp) :
    InlineFuseProof.isProgQName op.qGetterName = false := by
  cases op <;> decide

/-- Soundness of one static map `FixedIxvmKey::key_<stem>` from `checkFixedIxvmOp`. -/
theorem evalFn_key_op_of_check {s : Generic.Source GLF} {tbl : FlatFixedTables}
    {op : FixedIxvmOp} (hwf : tbl.isWellFormed = true)
    (hchk : checkFixedIxvmOp s tbl op = true)
    {idx : GLF} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalFn s.world op.qMapName [.field idx] h r h') :
    h' = h ∧ idx.val < op.rowCount tbl ∧
      ∃ row, (op.valueRowsConst GLF tbl)[idx.val]? = some row ∧ r = row.toValue := by
  unfold checkFixedIxvmOp at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hNoFn, hMap⟩, hIn⟩, hVal⟩, _⟩ := hchk
  obtain ⟨row, hlook, rfl, rfl⟩ := Gadgets.evalFn_map_inv s (World.checkNoFunction_sound hNoFn) ev
  obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
  obtain ⟨m0, hm0, hin, hout⟩ := World.checkMap_sound hMap
  rw [hm0, Option.some.injEq] at hfm
  subst hfm
  obtain ⟨ti, hti, htiRows⟩ := World.checkTable_sound hIn
  obtain ⟨tv, htv, htvRows⟩ := World.checkTable_sound hVal
  simp only [Aiur.Program.mapRows, hin, hout, hti, htv, htiRows, htvRows] at hmem
  have hkEq : key = Value.tuple [Value.field idx] := by
    have hcv : (Aiur.Constant.toValue (Value.tuple [Value.field idx]) : SourceValue GLF).toConstant? =
        some (Value.tuple [Value.field idx]) := Aiur.Constant.toConstant_toValue _
    simp only [Aiur.Constant.toValue, Aiur.Value.mapAddress, List.map] at hcv
    rw [hcv] at hkey
    exact (Option.some.inj hkey).symm
  subst hkEq
  obtain ⟨hlt, hget⟩ := mem_zip_indexRows_inv (flatFixedTables_rowCount_lt hwf op)
    (flatFixedTables_valueRows_length op) hmem
  exact ⟨rfl, hlt, row, hget, rfl⟩

/-- Soundness of one inline getter `FixedIxvmKey::get_<stem>` from `checkFixedIxvmOp`. -/
theorem evalFn_get_op_of_check {s : Generic.Source GLF} {tbl : FlatFixedTables}
    {op : FixedIxvmOp} (hwf : tbl.isWellFormed = true)
    (hchk : checkFixedIxvmOp s tbl op = true)
    {idx : GLF} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalFn s.world op.qGetterName [.field idx] h r h') :
    h' = h ∧ idx.val < op.rowCount tbl ∧
      ∃ row, (op.valueRowsConst GLF tbl)[idx.val]? = some row ∧ r = row.toValue := by
  have hgetter : Gadgets.WorldHasFn s.world op.qGetterName ["index"] (op.expectedGetterBody GLF) := by
    unfold checkFixedIxvmOp at hchk
    simp only [Bool.and_eq_true] at hchk
    exact World.worldHasFn_of_check s (qGetterName_noDollar op) hchk.2
  have hplain : Lower.isPlainExpr (op.expectedGetterBody GLF) = true := rfl
  obtain ⟨_, evBody⟩ := Gadgets.evalFn_plain_inv hgetter hplain ev
  simp only [FixedIxvmOp.expectedGetterBody] at evBody
  obtain ⟨v, hm, evArg, evCall⟩ := Gadgets.evalExpr_call1_inv evBody
  obtain ⟨hlook, rfl⟩ := Gadgets.evalExpr_var_inv evArg
  simp only [List.zip_cons_cons, List.zip_nil_right, List.find?_cons, beq_self_eq_true,
    Option.some.injEq, Prod.mk.injEq, true_and] at hlook
  subst hlook
  exact evalFn_key_op_of_check hwf hchk evCall

/-- Bundled operational contract for all nine `FixedIxvmKey::get_<stem>` lookup getters in `world`. -/
structure FixedIxvmContracts (world : World GLF) (tbl : FlatFixedTables) : Prop where
  wf : tbl.isWellFormed = true
  get_spec : ∀ (op : FixedIxvmOp) (idx : GLF) (h h' : Heap GLF) (r : SourceValue GLF),
    EvalFn world op.qGetterName [.field idx] h r h' →
    h' = h ∧ idx.val < op.rowCount tbl ∧
      ∃ row, (op.valueRowsConst GLF tbl)[idx.val]? = some row ∧ r = row.toValue

/-- Discharge `FixedIxvmContracts s.world tbl` from `checkFixedIxvmWorld s tbl = true`. -/
theorem FixedIxvmContracts.ofCheck {s : Generic.Source GLF} {tbl : FlatFixedTables}
    (h : checkFixedIxvmWorld s tbl = true) :
    FixedIxvmContracts s.world tbl := by
  unfold checkFixedIxvmWorld at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun op idx h0 h1 r ev => ?_⟩
  have hmem : op ∈ FixedIxvmOp.all := by cases op <;> simp [FixedIxvmOp.all]
  exact evalFn_get_op_of_check h.1 (h.2 op hmem) ev

/-- Transfer `FixedIxvmContracts` into the masked reference world `unfusedWorldExcept`. -/
theorem FixedIxvmContracts.unfusedWorldExcept {skip : List String} {s : Generic.Source GLF}
    {fns : List Fn} {tbl : FlatFixedTables}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (src : FixedIxvmContracts s.world tbl) :
    FixedIxvmContracts (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) tbl where
  wf := src.wf
  get_spec op idx h0 h1 r ev :=
    src.get_spec op idx h0 h1 r
      (InlineFuseDriverBridge.evalFn_unfusedWorldExcept_to_source hlib fns
        (qGetterName_nonProg op) ev)

/-! ## Section 2: Operational Contracts for `fixedIxvmOpBody` & Row Constructors -/

private def fieldRowVal (vs : List Nat) : SourceValue GLF :=
  Value.tuple (vs.map fun v : Nat => Value.field (v : GLF))

private theorem fieldRow_toValue (vs : List Nat) :
    Aiur.Constant.toValue (Value.tuple (vs.map fun v : Nat => (Value.field (v : GLF) : Aiur.Constant GLF))) =
      fieldRowVal vs := by
  simp [fieldRowVal, Aiur.Constant.toValue, Aiur.Value.mapAddress, List.map_map, Function.comp_def]

private theorem fieldScalar_toValue (v : Nat) :
    Aiur.Constant.toValue (Value.field (v : GLF) : Aiur.Constant GLF) =
      (Value.field (v : GLF) : SourceValue GLF) := by
  simp [Aiur.Constant.toValue, Aiur.Value.mapAddress]

private theorem nat_lt_pGL_of_wellFormed_scalar {tbl : FlatFixedTables}
    (hwf : tbl.isWellFormed = true) {op : FixedIxvmOp} {i v : Nat}
    (hget : (match op with
      | .metaVal => tbl.metaVals[i]?
      | .id => tbl.ids[i]?
      | .weight => tbl.weights[i]?
      | .romWidth => tbl.romWidths[i]?
      | _ => none) = some v) :
    v < FieldLower.goldilocksModulus := by
  unfold FlatFixedTables.isWellFormed at hwf
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at hwf
  obtain ⟨_, hMetaAll, _, _, _, _, hIdsAll, _, _, _, _, _, _, _, _, _, _, _, hWtAll, _, hRomAll, _⟩ := hwf
  cases op with
  | metaVal => exact hMetaAll v (List.mem_of_getElem? hget)
  | id => exact hIdsAll v (List.mem_of_getElem? hget)
  | weight => exact hWtAll v (List.mem_of_getElem? hget)
  | romWidth => exact hRomAll v (List.mem_of_getElem? hget)
  | _ => cases hget

private theorem flatRow_all_lt_pGL {tbl : FlatFixedTables} (hwf : tbl.isWellFormed = true)
    {op : FixedIxvmOp} {i : Nat} {row : List Nat}
    (hget : (match op with
      | .node => tbl.nodes[i]?
      | .lookup => tbl.lookups[i]?
      | .circuit => tbl.circuits[i]?
      | .tlimb => tbl.tlimbs[i]?
      | .prepCap => tbl.prepCap[i]?
      | _ => none) = some row) :
    ∀ x ∈ row, x < FieldLower.goldilocksModulus := by
  unfold FlatFixedTables.isWellFormed at hwf
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at hwf
  obtain ⟨_, _, _, hNodesAll, _, _, _, _, hLkAll, _, hCircAll, _, _, hTlimbAll, _, _, hPrepAll, _⟩ := hwf
  have h256 : 256 < FieldLower.goldilocksModulus := by decide
  cases op with
  | node => exact (hNodesAll row (List.mem_of_getElem? hget)).2
  | lookup => exact (hLkAll row (List.mem_of_getElem? hget)).2
  | circuit => exact (hCircAll row (List.mem_of_getElem? hget)).2
  | tlimb =>
    intro x hx
    exact Nat.lt_trans ((hTlimbAll row (List.mem_of_getElem? hget)).2 x hx) h256
  | prepCap =>
    intro x hx
    exact Nat.lt_trans ((hPrepAll row (List.mem_of_getElem? hget)).2 x hx) h256
  | _ => cases hget

/-- Evaluate the `foldr` of `let _fv<j> = _frow[offset + j]` bindings from `buildCtorFromRow`
without modifying the heap, installing `("_fv<j>", .field (rowVals[offset + j] : GLF))` for each
limb-typed field `j`. -/
private theorem eval_bindLimbFields {world : World GLF} {rowVals : List Nat} {offset : Nat}
    {body : Lower.Expr} {h h' : Heap GLF} {r : SourceValue GLF} :
    ∀ (pairs : List (Nat × Lower.Ty)) (env : Environment GLF Nat),
      env.find? (·.1 == "_frow") = some ("_frow", fieldRowVal rowVals) →
      (∀ p ∈ pairs, p.2 ≠ .field → offset + p.1 < rowVals.length) →
      (pairs.map Prod.fst).Nodup →
      EvalExpr world [] env
        (qualifyExprF GLF (pairs.foldr (init := body) fun (j, ft) acc =>
          if ft == .field then acc
          else letE s!"_fv{j}" (.index (vE "_frow") (offset + j)) acc)) h r h' →
      ∃ env',
        env'.find? (·.1 == "_frow") = some ("_frow", fieldRowVal rowVals) ∧
        (∀ p ∈ pairs, p.2 ≠ .field →
          ∃ v, rowVals[offset + p.1]? = some v ∧
            env'.find? (·.1 == s!"_fv{p.1}") = some (s!"_fv{p.1}", .field (v : GLF))) ∧
        (∀ k v, k ≠ "_frow" → (∀ p ∈ pairs, k ≠ s!"_fv{p.1}") →
          env.find? (·.1 == k) = some (k, v) → env'.find? (·.1 == k) = some (k, v)) ∧
        EvalExpr world [] env' (qualifyExprF GLF body) h r h'
  | [], env, hfrow, _, _, ev =>
    ⟨env, hfrow, (fun _ hm => by cases hm), (fun _ _ _ _ hl => hl), ev⟩
  | (j, ft) :: rest, env, hfrow, hbounds, hnd, ev => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hft : ft = .field
    · subst hft
      simp only [List.foldr_cons, beq_self_eq_true, ↓reduceIte] at ev
      obtain ⟨env', hf', hrest, hpres, evB⟩ := eval_bindLimbFields rest env hfrow
        (fun p hp hnf => hbounds p (List.mem_cons_of_mem _ hp) hnf) hnd.2 ev
      refine ⟨env', hf', ?_, ?_, evB⟩
      · intro p hp hnf
        rcases List.mem_cons.mp hp with rfl | hp
        · exact absurd rfl hnf
        · exact hrest p hp hnf
      · intro k v hkf hkn hl
        exact hpres k v hkf (fun p hp => hkn p (List.mem_cons_of_mem _ hp)) hl
    · have hbeq : (ft == .field) = false := beq_false_of_ne hft
      simp only [List.foldr_cons, hbeq, Bool.false_eq_true, ↓reduceIte, letE, vE,
        qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map,
        Generic.Pattern.map] at ev
      obtain ⟨v0, hm, evIdx, evRest⟩ := Gadgets.evalExpr_let_bind_inv ev
      obtain ⟨vt, evVar, hproj⟩ := Gadgets.evalExpr_index_inv evIdx
      obtain ⟨hlook, rfl⟩ := Gadgets.evalExpr_var_inv evVar
      rw [hfrow] at hlook
      cases Option.some.inj hlook
      have hlt : offset + j < rowVals.length := hbounds (j, ft) List.mem_cons_self hft
      have hget : rowVals[offset + j]? = some rowVals[offset + j] := List.getElem?_eq_getElem hlt
      simp only [fieldRowVal, projectValue, List.getElem?_map, hget, Option.map_some, pure,
        Except.pure, Except.ok.injEq] at hproj
      subst hproj
      have hneFrow : (s!"_fv{j}" == "_frow") = false := by
        have hne : s!"_fv{j}" ≠ "_frow" := by
          intro heq
          have h2 : (s!"_fv{j}").toList[2]? = ("_frow").toList[2]? :=
            congrArg (fun s => s.toList[2]?) heq
          have hfvL : (toString "_fv" : String).toList = ['_', 'f', 'v'] := rfl
          have hfrL : ("_frow" : String).toList = ['_', 'f', 'r', 'o', 'w'] := rfl
          simp only [String.toList_append, hfvL, hfrL, List.cons_append, List.nil_append,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
          cases h2
        exact beq_false_of_ne hne
      have hfrow' : ((s!"_fv{j}", Value.field (rowVals[offset + j] : GLF)) :: env).find?
          (·.1 == "_frow") = some ("_frow", fieldRowVal rowVals) := by
        simp only [List.find?_cons, hneFrow]
        exact hfrow
      obtain ⟨env', hf', hrest, hpres, evB⟩ := eval_bindLimbFields rest
        ((s!"_fv{j}", Value.field (rowVals[offset + j] : GLF)) :: env) hfrow'
        (fun p hp hnf => hbounds p (List.mem_cons_of_mem _ hp) hnf) hnd.2 evRest
      refine ⟨env', hf', ?_, ?_, evB⟩
      · intro p hp hnf
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨rowVals[offset + j], hget, ?_⟩
          apply hpres s!"_fv{j}" (.field (rowVals[offset + j] : GLF))
          · intro heq
            exact absurd (beq_iff_eq.mpr heq) (by rw [hneFrow]; decide)
          · intro q hq heq
            have hqne : q.1 ≠ j := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
            have : toString j = toString q.1 := by
              have h1 : ("_fv" ++ toString j).toList = ("_fv" ++ toString q.1).toList :=
                congrArg String.toList heq
              simp only [String.toList_append, List.append_cancel_left_eq] at h1
              exact String.ext h1
            exact hqne (Nat.repr_inj.mp this).symm
          · simp
        · exact hrest p hp hnf
      · intro k v hkf hkn hl
        have hknej : (s!"_fv{j}" == k) = false :=
          beq_false_of_ne (Ne.symm (hkn (j, ft) List.mem_cons_self))
        apply hpres k v hkf (fun p hp => hkn p (List.mem_cons_of_mem _ hp))
        simp only [List.find?_cons, hknej]
        exact hl

private theorem list_nodup_mapIdx_fst {α : Type} (xs : List α) :
    ((xs.mapIdx fun j x => (j, x)).map Prod.fst).Nodup := by
  have h : (xs.mapIdx fun j x => (j, x)).map Prod.fst = List.range xs.length := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [h]
  exact List.nodup_range

/-- Check whether `ft` (`.field` or `limbsTy`) matches `r : BigRep` for a canonical value `v < p_GL`
(and if `r = .base (.nat b)` or `.base .w8`, checks `v` fits the bound). -/
def fieldRepFitsVal (ft : Lower.Ty) (r : BigRep) (v : Nat) : Bool :=
  if ft == .field then
    match r with
    | .base (.nat b) => decide (v < min b natLimit)
    | .base .w8 => decide (v < 256)
    | .base .w16 => decide (v < 65536)
    | _ => false
  else
    decide (ft == limbsTy && r == .bigNat)

private theorem fieldRepFitsVal_needsPtr_false {fast : BigNatLower.FastRepEnv} {owner : Nat}
    {ft : Lower.Ty} {r : BigRep} {v : Nat} (h : fieldRepFitsVal ft r v = true) :
    bigDataFieldNeedsPtr fast owner r = false := by
  unfold fieldRepFitsVal at h
  split at h
  · cases r with
    | bigNat => cases h
    | base br =>
      cases br <;> simp at h <;> rfl
  · simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.2]; rfl

/-- Evaluate constructor argument expressions of `buildCtorFromRow` and produce `BTVRDataFields`
on the final extended heap. -/
private theorem eval_buildCtorArgs {world : World GLF} {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {d ci : Nat} {rowVals : List Nat} {offset : Nat}
    (agree : Agree world W (· ∈ byteNames))
    (kernel : KernelPrimContracts world)
    {env : Environment GLF Nat}
    (hfrow : env.find? (·.1 == "_frow") = some ("_frow", fieldRowVal rowVals))
    (hrowLt : ∀ x ∈ rowVals, x < FieldLower.goldilocksModulus) :
    ∀ (fi : Nat) (fl : List Shape) (fts : List Lower.Ty) (vs : List (SourceValue GLF))
      {h h' : Heap GLF},
      fl.length = fts.length →
      (∀ (j : Nat) (ft : Lower.Ty), fts[j]? = some ft →
        offset + (fi + j) < rowVals.length ∧
        (ft ≠ .field → ∃ v, rowVals[offset + (fi + j)]? = some v ∧
          env.find? (·.1 == s!"_fv{fi + j}") = some (s!"_fv{fi + j}", .field (v : GLF)))) →
      (∀ (j : Nat) (sh : Shape) (ft : Lower.Ty) (v : Nat),
        fl[j]? = some sh → fts[j]? = some ft → rowVals[offset + (fi + j)]? = some v →
        fieldRepFitsVal ft (bigDataFieldRep plan (bigFast P cert) d ci (fi + j) sh) v = true) →
      EvalArgs world [] env
        ((fts.mapIdx fun j ft =>
          if ft == .field then .index (vE "_frow") (offset + (fi + j))
          else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{fi + j}")).map (qualifyExprF GLF))
        h vs h' →
      Heap.Extends h h' ∧
      BTVRDataFields P cert plan (bigFast P cert) h' d ci fi fl
        (((rowVals.drop (offset + fi)).take fts.length).map fun v => Fir.Val.lit (.nat v)) vs
  | fi, [], [], _, h, h', _, _, _, evArgs => by
    cases evArgs
    exact ⟨Heap.Extends.refl h, by simp [BTVRDataFields.nil]⟩
  | fi, _ :: _, [], _, _, _, hlen, _, _, _ => by cases hlen
  | fi, [], _ :: _, _, _, _, hlen, _, _, _ => by cases hlen
  | fi, sh :: fl, ft :: fts, vs, h, h', hlen, hvars, hfits, evArgs => by
    simp only [List.mapIdx_cons, Nat.add_zero, List.map_cons] at evArgs
    cases evArgs with
    | cons evHead evTail =>
      rename_i vhd hm vtl
      have hv0 := hvars 0 ft rfl
      have hlt0 : offset + fi < rowVals.length := by simpa using hv0.1
      have hget0 : rowVals[offset + fi]? = some rowVals[offset + fi] := List.getElem?_eq_getElem hlt0
      have hfit0 : fieldRepFitsVal ft (bigDataFieldRep plan (bigFast P cert) d ci fi sh)
          rowVals[offset + fi] = true := by
        simpa using hfits 0 sh ft rowVals[offset + fi] rfl rfl (by simp [hget0])
      have hhead : Heap.Extends h hm ∧
          BTVR P cert plan (bigFast P cert) hm
            (bigDataFieldRep plan (bigFast P cert) d ci fi sh)
            (.lit (.nat rowVals[offset + fi])) vhd := by
        by_cases hft : ft = .field
        · subst hft
          simp only [beq_self_eq_true, ↓reduceIte, vE, qualifyExprF, Lower.qualifyExpr,
            Generic.Expr.map] at evHead
          obtain ⟨vt, evVar, hproj⟩ := Gadgets.evalExpr_index_inv evHead
          obtain ⟨hlook, rfl⟩ := Gadgets.evalExpr_var_inv evVar
          rw [hfrow] at hlook
          cases Option.some.inj hlook
          simp only [fieldRowVal, projectValue, List.getElem?_map, hget0, Option.map_some, pure,
            Except.pure, Except.ok.injEq] at hproj
          subst hproj
          refine ⟨Heap.Extends.refl hm, ?_⟩
          unfold fieldRepFitsVal at hfit0
          simp only [beq_self_eq_true, ↓reduceIte] at hfit0
          cases hrep : bigDataFieldRep plan (bigFast P cert) d ci fi sh with
          | bigNat => rw [hrep] at hfit0; cases hfit0
          | base br =>
            rw [hrep] at hfit0
            cases br with
            | nat _ => exact BTVR.nat (by simpa using hfit0)
            | w8 => exact BTVR.w8 (by simpa using hfit0)
            | w16 => exact BTVR.w16 (by simpa using hfit0)
            | _ => cases hfit0
        · have hbeq : (ft == .field) = false := beq_false_of_ne hft
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at evHead
          obtain ⟨v0, hv0get, hfv0⟩ := hv0.2 hft
          have hveq : v0 = rowVals[offset + fi] := by
            have h0 : rowVals[offset + (fi + 0)]? = some rowVals[offset + fi] := by
              rw [Nat.add_zero]; exact hget0
            exact Option.some.inj (hv0get.symm.trans h0)
          subst hveq
          have hfv0' : env.find? (·.1 == s!"_fv{fi}") =
              some (s!"_fv{fi}", .field (rowVals[offset + fi] : GLF)) := by simpa using hfv0
          obtain ⟨ext0, hrepC⟩ := fastEncodeVar_world agree kernel hfv0' evHead
          have hvlt : rowVals[offset + fi] < FieldLower.goldilocksModulus :=
            hrowLt _ (List.getElem_mem hlt0)
          have hvalEq : ((rowVals[offset + fi] : GLF)).val = rowVals[offset + fi] :=
            zmod_val_natCast_of_lt hvlt
          rw [hvalEq] at hrepC
          unfold fieldRepFitsVal at hfit0
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
            Bool.and_eq_true, beq_iff_eq] at hfit0
          rw [hfit0.2]
          exact ⟨ext0, BTVR.bigNat hrepC.toRepLimbs⟩
      have htailMap :
          (List.mapIdx (fun j ft =>
            if ft == .field then Generic.Expr.index (vE "_frow") (offset + (fi + (j + 1)))
            else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{fi + (j + 1)}")) fts) =
          (List.mapIdx (fun j ft =>
            if ft == .field then Generic.Expr.index (vE "_frow") (offset + (fi + 1 + j))
            else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{fi + 1 + j}")) fts) := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp only [List.getElem_mapIdx]
          have hadd : fi + (j + 1) = fi + 1 + j := by omega
          rw [hadd]
      have evTail' : EvalArgs world [] env
          ((fts.mapIdx fun j ft =>
            if ft == .field then .index (vE "_frow") (offset + (fi + 1 + j))
            else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{fi + 1 + j}")).map (qualifyExprF GLF))
          hm vtl h' := by
        rw [← htailMap]
        simpa [List.mapIdx_cons, Nat.add_assoc] using evTail
      obtain ⟨extTl, hbtvrTl⟩ := eval_buildCtorArgs agree kernel hfrow hrowLt (fi + 1) fl fts vtl
        (Nat.succ.inj hlen)
        (fun j ft hj => by
          have := hvars (j + 1) ft (by simpa using hj)
          have hadd : fi + (j + 1) = fi + 1 + j := by omega
          simpa [hadd] using this)
        (fun j sh ft v hsh hft hv => by
          have hadd : fi + (j + 1) = fi + 1 + j := by omega
          have := hfits (j + 1) sh ft v (by simpa using hsh) (by simpa using hft) (by simpa [hadd] using hv)
          simpa [hadd] using this)
        evTail'
      have htake : (rowVals.drop (offset + fi)).take (fts.length + 1) =
          rowVals[offset + fi] :: (rowVals.drop (offset + (fi + 1))).take fts.length := by
        rw [List.drop_eq_getElem_cons hlt0, List.take_succ_cons]
        have hadd : offset + fi + 1 = offset + (fi + 1) := by omega
        rw [hadd]
      rw [List.length_cons, htake, List.map_cons]
      exact ⟨hhead.1.trans extTl,
        BTVRDataFields.consInline (fieldRepFitsVal_needsPtr_false hfit0)
          (hhead.2.extend extTl) hbtvrTl⟩

private theorem evalArgs_mapIdx_eq_zero {world : World GLF} {offset : Nat}
    {env : Environment GLF Nat} {fts : List Lower.Ty} {h h' : Heap GLF} {vs : List (SourceValue GLF)}
    (ev : SourceSemantics.EvalArgs world [] env
      ((fts.mapIdx fun j ft =>
        if ft == .field then .index (vE "_frow") (offset + j)
        else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{j}")).map (qualifyExprF GLF)) h vs h') :
    SourceSemantics.EvalArgs world [] env
      ((fts.mapIdx fun j ft =>
        if ft == .field then .index (vE "_frow") (offset + (0 + j))
        else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{0 + j}")).map (qualifyExprF GLF)) h vs h' := by
  have heq : (fts.mapIdx fun j ft =>
      if ft == .field then Generic.Expr.index (vE "_frow") (offset + j)
      else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{j}")) =
    (fts.mapIdx fun j ft =>
      if ft == .field then Generic.Expr.index (vE "_frow") (offset + (0 + j))
      else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{0 + j}")) := by
    apply List.ext_getElem
    · simp
    · intro j _ _
      simp
  rwa [← heq]

/-- Operational `BTVR` soundness of `FixedIxvmLink.buildCtorFromRow` for both unboxed (`boxed = false`)
and pointer-boxed (`boxed = true`) constructors `ci` of data declaration `d`. -/
theorem eval_buildCtorFromRow_btvr {world : World GLF} {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {d ci idx : Nat} {D : DataDecl CtorKey} {c : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {fl : List Shape}
    {enumName ctorName : String} {boxed : Bool} {offset : Nat} {fts : List Lower.Ty}
    {rowVals : List Nat} {env : Environment GLF Nat} {h h' : Heap GLF} {r : SourceValue GLF}
    (agree : Agree world W (· ∈ byteNames))
    (kernel : KernelPrimContracts world)
    (hptr : (bigFast P cert).isPtrData d = boxed)
    (hdata : cert.data? d = some D)
    (hctor : D.ctors[ci]? = some (c.key, fl))
    (atIdx : P.ctors[idx]? = some entry)
    (keyEq : entry.key = c.key)
    (hflen : fl.length = entry.arity)
    (hftLen : fts.length = entry.arity)
    (hEnum : qualifyName enumName = dataQName d)
    (hCtor : ctorName = ctorNameOf idx c.key)
    (hrowLen : offset + fts.length ≤ rowVals.length)
    (hrowLt : ∀ x ∈ rowVals, x < FieldLower.goldilocksModulus)
    (hfits : ∀ (j : Nat) (sh : Shape) (ft : Lower.Ty) (v : Nat),
      fl[j]? = some sh → fts[j]? = some ft → rowVals[offset + j]? = some v →
      fieldRepFitsVal ft (bigDataFieldRep plan (bigFast P cert) d ci j sh) v = true)
    (hfrow : env.find? (·.1 == "_frow") = some ("_frow", fieldRowVal rowVals))
    (ev : EvalExpr world [] env
      (qualifyExprF GLF (buildCtorFromRow enumName ctorName boxed offset fts)) h r h') :
    Heap.Extends h h' ∧
    BTVR P cert plan (bigFast P cert) h' (.base (.data d))
      (.ctor c (((rowVals.drop offset).take fts.length).map fun v => Fir.Val.lit (.nat v))) r := by
  unfold buildCtorFromRow at ev
  obtain ⟨env', hfrow', hfv, _, evRet⟩ := eval_bindLimbFields
    (fts.mapIdx fun j ft => (j, ft)) env hfrow
    (fun p hp _ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
      omega)
    (list_nodup_mapIdx_fst fts) ev
  have hvars : ∀ (j : Nat) (ft : Lower.Ty), fts[j]? = some ft →
      offset + (0 + j) < rowVals.length ∧
      (ft ≠ .field → ∃ v, rowVals[offset + (0 + j)]? = some v ∧
        env'.find? (·.1 == s!"_fv{0 + j}") = some (s!"_fv{0 + j}", .field (v : GLF))) := by
    intro j ft hj
    have hjlt : j < fts.length := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨by omega, fun hnf => ?_⟩
    have hmem : (j, ft) ∈ fts.mapIdx fun j ft => (j, ft) := by
      refine List.mem_mapIdx.mpr ⟨j, hjlt, ?_⟩
      simp [(List.getElem?_eq_some_iff.mp hj).2]
    simpa using hfv (j, ft) hmem hnf
  have htakeLen : (((rowVals.drop offset).take fts.length).map fun v => Fir.Val.lit (.nat v)).length =
      entry.arity := by
    simp only [List.length_map, List.length_take, List.length_drop]
    omega
  have hinst : instanceName [] (qualifyName enumName) (some []) = dataQName d := by
    simp [instanceName, Instance.symbol, hEnum]
  cases boxed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map,
      Option.map_some, List.map_nil] at evRet
    cases evRet with
    | construct evArgs =>
      rename_i ws
      rw [hinst, hCtor]
      have evArgs' : SourceSemantics.EvalArgs world [] env'
          ((fts.mapIdx fun j ft =>
            if ft == .field then .index (vE "_frow") (offset + j)
            else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{j}")).map (qualifyExprF GLF))
          h ws h' := by
        rw [List.map_map] at evArgs
        exact evArgs
      obtain ⟨ext, hfields⟩ := eval_buildCtorArgs agree kernel hfrow' hrowLt 0 fl fts ws
        (hflen.trans hftLen.symm) hvars (by simpa using hfits) (evalArgs_mapIdx_eq_zero evArgs')
      refine ⟨ext, BTVR.dataVal hptr hdata hctor atIdx keyEq htakeLen hflen ?_⟩
      simpa using hfields
  | true =>
    simp only [↓reduceIte, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map,
      Option.map_some, List.map_nil] at evRet
    cases evRet with
    | store evCtor =>
      rename_i input middle
      cases evCtor with
      | construct evArgs =>
        rename_i ws
        rw [hinst, hCtor]
        have evArgs' : SourceSemantics.EvalArgs world [] env'
            ((fts.mapIdx fun j ft =>
              if ft == .field then .index (vE "_frow") (offset + j)
              else GoldilocksLimbMul.fastEncodeExpr (vE s!"_fv{j}")).map (qualifyExprF GLF))
            h ws middle := by
          rw [List.map_map] at evArgs
          exact evArgs
        obtain ⟨ext, hfields⟩ := eval_buildCtorArgs agree kernel hfrow' hrowLt 0 fl fts ws
          (hflen.trans hftLen.symm) hvars (by simpa using hfits) (evalArgs_mapIdx_eq_zero evArgs')
        have extStore : Heap.Extends middle (middle ++ [Value.construct (dataQName d) (ctorNameOf idx c.key) ws]) :=
          Heap.Extends.append_right middle _
        have hAt : (middle ++ [Value.construct (dataQName d) (ctorNameOf idx c.key) ws])[middle.length]? =
            some (Value.construct (dataQName d) (ctorNameOf idx c.key) ws) := by simp
        have hty : (Value.construct (dataQName d) (ctorNameOf idx c.key) ws : SourceValue GLF).type =
            .enum (dataQName d) := by simp [Value.type]
        rw [hty]
        refine ⟨ext.trans extStore,
          BTVR.dataPtrVal hptr hAt hdata hctor atIdx keyEq htakeLen hflen ?_⟩
        exact (by simpa using hfields : BTVRDataFields P cert plan (bigFast P cert) middle d ci 0 fl _ ws).extend extStore

/-! ## Section 3: Generic Concrete FIR Encoding & `List.get?` Simulation -/

/-- Pinned FIR `CtorInfo`s for `FixedKeyBox`, `FixedKeyData`, and all nine table element/list types. -/
structure FixedKeyCtorLayout where
  dFk : Nat
  cFkNil : CtorInfo
  cFkBox : CtorInfo
  cFkData : CtorInfo
  boxHasRest : Bool := true
  cNatNil : CtorInfo
  cNatCons : CtorInfo
  cNodeNil : CtorInfo
  cNodeCons : CtorInfo
  cNodes : List CtorInfo
  cLkNil : CtorInfo
  cLkCons : CtorInfo
  cLkRow : CtorInfo
  cCircNil : CtorInfo
  cCircCons : CtorInfo
  cCircRow : CtorInfo
  cU64Nil : CtorInfo
  cU64Cons : CtorInfo
  cU64Bytes : CtorInfo

/-- Encode a list of FIR values with nil/cons `CtorInfo`s. -/
def encodeFirList (cNil cCons : CtorInfo) : List Val → Val
  | [] => .ctor cNil []
  | x :: xs => .ctor cCons [x, encodeFirList cNil cCons xs]

/-- Encode a single 4-word `SysNode` row `[tag, f0, f1, f2]` using `cNodes[tag]?`. -/
def encodeFirSysNode (cNodes : List CtorInfo) (row : List Nat) : Val :=
  let tag := row.getD 0 0
  let arity := (sysNodeCtorArity tag).getD 0
  let c := cNodes.getD tag default
  .ctor c (((row.drop 1).take arity).map fun v => .lit (.nat v))

/-- Encode a single flat row `[v0, ..., v{k-1}]` into a FIR struct constructor `c`. -/
def encodeFirRowStruct (c : CtorInfo) (row : List Nat) : Val :=
  .ctor c (row.map fun v => .lit (.nat v))

/-- The nine field values of `FixedKeyData` for `tbl` in declaration order (`0..8`). -/
def encodeFirFixedKeyDataFields (L : FixedKeyCtorLayout) (tbl : FlatFixedTables) : List Val :=
  [ encodeFirList L.cNatNil L.cNatCons (tbl.metaVals.map fun v => .lit (.nat v)),
    encodeFirList L.cNodeNil L.cNodeCons (tbl.nodes.map (encodeFirSysNode L.cNodes)),
    encodeFirList L.cNatNil L.cNatCons (tbl.ids.map fun v => .lit (.nat v)),
    encodeFirList L.cLkNil L.cLkCons (tbl.lookups.map (encodeFirRowStruct L.cLkRow)),
    encodeFirList L.cCircNil L.cCircCons (tbl.circuits.map (encodeFirRowStruct L.cCircRow)),
    encodeFirList L.cU64Nil L.cU64Cons (tbl.tlimbs.map (encodeFirRowStruct L.cU64Bytes)),
    encodeFirList L.cU64Nil L.cU64Cons (tbl.prepCap.map (encodeFirRowStruct L.cU64Bytes)),
    encodeFirList L.cNatNil L.cNatCons (tbl.weights.map fun v => .lit (.nat v)),
    encodeFirList L.cNatNil L.cNatCons (tbl.romWidths.map fun v => .lit (.nat v)) ]

/-- Encode `FlatFixedTables` into the concrete FIR value of `FixedKeyBox.box (FixedKeyData.mk ...)`. -/
def encodeFirFixedKeyBox (L : FixedKeyCtorLayout) (tbl : FlatFixedTables) : Val :=
  let vData := .ctor L.cFkData (encodeFirFixedKeyDataFields L tbl)
  if L.boxHasRest then .ctor L.cFkBox [vData, .ctor L.cFkNil []]
  else .ctor L.cFkBox [vData]

/-- Helper finding the unique matching branch for constructor key `ck` in a `Fir.Code.case` alt list
(supporting either an explicit alt `Alt.mk ck body` or fallback `dOpt = some body` when no earlier
alt has key `ck`). -/
def findCaseArm (alts : List Alt) (dOpt : Option Code) (ck : CtorKey) : Option Code :=
  match alts with
  | [] => dOpt
  | .mk k body :: rest => if k == ck then some body else findCaseArm rest dOpt ck

private theorem evalAlts_eq_findCaseArm {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {alts : List Alt} {dOpt : Option Code} {ck : CtorKey} {body : Code}
    (h : findCaseArm alts dOpt ck = some body) :
    IxCC.Fir.evalAlts P k ρ J ck alts dOpt = IxCC.Fir.eval P k ρ J body := by
  induction alts with
  | nil =>
    simp only [findCaseArm] at h
    simp [IxCC.Fir.evalAlts, h]
  | cons a rest ih =>
    rcases a with ⟨k', b'⟩
    simp only [findCaseArm] at h
    by_cases hk : k' = ck
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [IxCC.Fir.evalAlts]
    · have hbeq : (k' == ck) = false := beq_false_of_ne hk
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      simp only [IxCC.Fir.evalAlts, hk, ↓reduceIte]
      exact ih h

/-- Check that `code` extracts head of `xsVar` (`cConsKey` field 0) and returns it. -/
def checkConsHeadArm (xsVar : IxCC.Fir.Var) (cConsKey : CtorKey) : Code → Bool
  | .bind hd (.proj y ck 0) (.ret (.var hd')) => y == xsVar && ck == cConsKey && hd == hd'
  | _ => false

/-- Check that `code` extracts tail of `xsVar` (`cConsKey` field 1) into a variable distinct from
`predVar` and tail-calls `fid` with `[tl, predVar]` (or `[predVar, tl]` when `swapped = true`). -/
def checkConsTailArm (fid : FunId) (xsVar predVar : IxCC.Fir.Var) (cConsKey : CtorKey)
    (swapped : Bool := false) : Code → Bool
  | .bind tl (.proj y ck 1) (.tcall g [.var a0, .var a1]) =>
    y == xsVar && ck == cConsKey && g == fid && tl != predVar &&
    if swapped then a0 == predVar && a1 == tl else a0 == tl && a1 == predVar
  | _ => false

private theorem firEval_bind_proj {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x y : IxCC.Fir.Var} {ck : CtorKey} {i : Nat} {c' : Code}
    {ci : CtorInfo} {fs : List Val} {v : Val}
    (hy : ρ.get? y = some (.ctor ci fs)) (hck : ci.key = ck) (hi : fs[i]? = some v) :
    IxCC.Fir.eval P k ρ J (.bind x (.proj y ck i) c') =
      IxCC.Fir.eval P k (ρ.insert x v) J c' := by
  rw [IxCC.Fir.eval]
  · simp only [IxCC.Fir.evalRhs, IxCC.Fir.Val.asCtor, hy, hck, ↓reduceIte, hi,
      IxCC.Sem.Result.ofOption]
  · intro _ _ h; cases h

private theorem firEval_ret_var {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {v : Val} (hx : ρ.get? x = some v) :
    IxCC.Fir.eval P k ρ J (.ret (.var x)) = .ok v := by
  rw [IxCC.Fir.eval]
  simp [Arg.eval, hx, IxCC.Sem.Result.ofOption]

private theorem firEval_bind_natSub {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x y : IxCC.Fir.Var} {m n : Nat} {c' : Code}
    (hy : ρ.get? y = some (.lit (.nat m))) :
    IxCC.Fir.eval P k ρ J (.bind x (.prim .natSub [.var y, .lit (.nat n)]) c') =
      IxCC.Fir.eval P k (ρ.insert x (.lit (.nat (m - n)))) J c' := by
  rw [IxCC.Fir.eval]
  · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, Arg.eval, hy, IxCC.Fir.primResult,
      IxCC.Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2]
  · intro _ _ h; cases h

private theorem eval_consTailArm {P : Program} {n : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {fid : FunId} {xsVar predVar : IxCC.Fir.Var} {cNil cCons : CtorInfo}
    {hd : Val} {tl : List Val} {v : Val} {arm : Code} {swapped : Bool}
    (hxs : ρ.get? xsVar = some (encodeFirList cNil cCons (hd :: tl)))
    (hpred : ρ.get? predVar = some (.lit (.nat n)))
    (hchk : checkConsTailArm fid xsVar predVar cCons.key swapped arm = true)
    (hrec : IxCC.Fir.evalCall P (n + 1) fid
      (if swapped then [.lit (.nat n), encodeFirList cNil cCons tl]
       else [encodeFirList cNil cCons tl, .lit (.nat n)]) = .ok v) :
    IxCC.Fir.eval P (n + 1) ρ J arm = .ok v := by
  cases arm with
  | bind tlV rhs rest =>
    cases rhs with
    | proj y ck idx =>
      cases idx with
      | zero => simp [checkConsTailArm] at hchk
      | succ idx' =>
        cases idx' with
        | succ _ => simp [checkConsTailArm] at hchk
        | zero =>
          cases rest with
          | tcall g as =>
            match as with
            | [.var a0, .var a1] =>
              cases swapped with
              | false =>
                simp only [checkConsTailArm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                  beq_iff_eq, bne_iff_ne] at hchk hrec
                obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hne⟩, ha0, hpEq⟩ := hchk
                subst ha0; subst hpEq
                rw [firEval_bind_proj hxs rfl rfl, IxCC.Fir.eval_tcall]
                have htlGet : (ρ.insert a0 (encodeFirList cNil cCons tl)).get? a0 =
                    some (encodeFirList cNil cCons tl) := IxCC.Src.NatMap.get?_insert_self _ _ _
                have hpGet : (ρ.insert a0 (encodeFirList cNil cCons tl)).get? a1 =
                    some (.lit (.nat n)) := by
                  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (Ne.symm hne)]
                  exact hpred
                simp only [IxCC.Fir.evalArgs, Arg.eval, htlGet, hpGet,
                  IxCC.Sem.Result.ofOption, ← IxCC.Fir.run_eq]
                exact hrec
              | true =>
                simp only [checkConsTailArm, ↓reduceIte, Bool.and_eq_true,
                  beq_iff_eq, bne_iff_ne] at hchk hrec
                obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hne⟩, hpEq, ha1⟩ := hchk
                subst ha1; subst hpEq
                rw [firEval_bind_proj hxs rfl rfl, IxCC.Fir.eval_tcall]
                have htlGet : (ρ.insert a1 (encodeFirList cNil cCons tl)).get? a1 =
                    some (encodeFirList cNil cCons tl) := IxCC.Src.NatMap.get?_insert_self _ _ _
                have hpGet : (ρ.insert a1 (encodeFirList cNil cCons tl)).get? a0 =
                    some (.lit (.nat n)) := by
                  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (Ne.symm hne)]
                  exact hpred
                simp only [IxCC.Fir.evalArgs, Arg.eval, htlGet, hpGet,
                  IxCC.Sem.Result.ofOption, ← IxCC.Fir.run_eq]
                exact hrec
            | [] | [_] | _ :: _ :: _ :: _ | [.lit _, _] | [.erased, _] | [_, .lit _] | [_, .erased] =>
              simp [checkConsTailArm] at hchk
          | _ => simp [checkConsTailArm] at hchk
    | _ => simp [checkConsTailArm] at hchk
  | _ => simp [checkConsTailArm] at hchk

private theorem eval_consHeadArm {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {xsVar : IxCC.Fir.Var} {cNil cCons : CtorInfo} {hd : Val} {tl : List Val} {arm : Code}
    (hxs : ρ.get? xsVar = some (encodeFirList cNil cCons (hd :: tl)))
    (hchk : checkConsHeadArm xsVar cCons.key arm = true) :
    IxCC.Fir.eval P k ρ J arm = .ok hd := by
  cases arm with
  | bind hdV rhs rest =>
    cases rhs with
    | proj y ck idx =>
      cases idx with
      | succ _ => simp [checkConsHeadArm] at hchk
      | zero =>
        cases rest with
        | ret a =>
          cases a with
          | var hdV' =>
            simp only [checkConsHeadArm, Bool.and_eq_true, beq_iff_eq] at hchk
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hchk
            rw [firEval_bind_proj hxs rfl rfl]
            exact firEval_ret_var (IxCC.Src.NatMap.get?_insert_self _ _ _)
          | _ => simp [checkConsHeadArm] at hchk
        | _ => simp [checkConsHeadArm] at hchk
    | _ => simp [checkConsHeadArm] at hchk
  | _ => simp [checkConsHeadArm] at hchk

/-- Check that the `natSucc` arm of a recursive list-lookup function computes `idx - 1` (either via
`.proj idxVar natSucc 0` or `.prim .natSub [.var idxVar, .lit (.nat 1)]`) and cases on `xsVar` to
tail-call `fid` with `[tl, pred]` (or `[pred, tl]` when `swapped = true`). -/
def checkListSuccArm (P : Program) (fid : FunId) (xsVar idxVar : IxCC.Fir.Var)
    (cConsKey : CtorKey) (swapped : Bool := false) : Code → Bool
  | .bind pred (.proj y ck 0) (.case x alts dOpt) =>
    y == idxVar && P.known.natSucc == some ck && x == xsVar &&
    pred != xsVar &&
    match findCaseArm alts dOpt cConsKey with
    | some arm => checkConsTailArm fid xsVar pred cConsKey swapped arm
    | none => false
  | .bind pred (.prim .natSub [.var y, .lit (.nat 1)]) (.case x alts dOpt) =>
    y == idxVar && x == xsVar && pred != xsVar &&
    match findCaseArm alts dOpt cConsKey with
    | some arm => checkConsTailArm fid xsVar pred cConsKey swapped arm
    | none => false
  | _ => false

/-- Decidable check that FIR function `fid` in `P` implements structural `(xs, idx)` (or `(idx, xs)`
when `swapped = true`) list lookup on `(cNilKey, cConsKey)`. -/
def checkListLookupFir (P : Program) (fid : FunId) (cConsKey : CtorKey)
    (swapped : Bool := false) : Bool :=
  match P.known.natZero, P.known.natSucc, P.fun? fid with
  | some kZero, some kSucc, some fd =>
    match fd.params with
    | [(p0, _), (p1, _)] =>
      let xsVar := if swapped then p1 else p0
      let idxVar := if swapped then p0 else p1
      xsVar != idxVar &&
      match fd.body with
      | .case scrut alts dOpt =>
        scrut == idxVar &&
        (match findCaseArm alts dOpt kZero with
         | some (.case x0 alts0 d0) =>
           x0 == xsVar &&
           match findCaseArm alts0 d0 cConsKey with
           | some arm0 => checkConsHeadArm xsVar cConsKey arm0
           | none => false
         | _ => false) &&
        (match findCaseArm alts dOpt kSucc with
         | some armS => checkListSuccArm P fid xsVar idxVar cConsKey swapped armS
         | none => false)
      | _ => false
    | _ => false
  | _, _, _ => false

/-- **Generic FIR simulation for monomorphic list lookups**: for any element list `elems` and
in-bounds index `i < elems.length`, `Fir.evalCall` evaluates `fid` on `(elems, i)` (or `(i, elems)`
when `swapped = true`) to `.ok elems[i]` in exactly `i + 1` ticks. -/
theorem checkListLookupFir_sound {P : Program} {fid : FunId} {cNil cCons : CtorInfo}
    {swapped : Bool} (hchk : checkListLookupFir P fid cCons.key swapped = true) :
    ∀ (elems : List Val) (i : Nat) (v : Val),
      elems[i]? = some v →
      IxCC.Fir.evalCall P (i + 1) fid
        (if swapped then [.lit (.nat i), encodeFirList cNil cCons elems]
         else [encodeFirList cNil cCons elems, .lit (.nat i)]) = .ok v := by
  unfold checkListLookupFir at hchk
  cases hz : P.known.natZero with
  | none => simp [hz] at hchk
  | some kZero =>
  cases hs : P.known.natSucc with
  | none => simp [hz, hs] at hchk
  | some kSucc =>
  cases hfun : P.fun? fid with
  | none => simp [hz, hs, hfun] at hchk
  | some fd =>
  simp only [hz, hs, hfun] at hchk
  cases hp : fd.params with
  | nil => simp [hp] at hchk
  | cons p0 rest0 =>
  cases rest0 with
  | nil => simp [hp] at hchk
  | cons p1 rest1 =>
  cases rest1 with
  | cons _ _ => simp [hp] at hchk
  | nil =>
    rcases p0 with ⟨p0v, _⟩
    rcases p1 with ⟨p1v, _⟩
    simp only [hp] at hchk
    let xsVar := if swapped then p1v else p0v
    let idxVar := if swapped then p0v else p1v
    cases hb : fd.body with
    | case scrut alts dOpt =>
      simp only [hb, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hchk
      obtain ⟨hneVars, ⟨hscrut, hZero⟩, hSucc⟩ := hchk
      rw [hscrut] at hb
      clear hscrut scrut
      have hEnvGet : ∀ (vXs vIdx : Val),
          let ρ := IxCC.Fir.bindAll .leaf [p0v, p1v] (if swapped then [vIdx, vXs] else [vXs, vIdx])
          ρ.get? (if swapped then p1v else p0v) = some vXs ∧
          ρ.get? (if swapped then p0v else p1v) = some vIdx := by
        intro vXs vIdx
        cases swapped with
        | false =>
          have hne : p0v ≠ p1v := by simpa [xsVar, idxVar] using hneVars
          refine ⟨?_, ?_⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, IxCC.Fir.bindAll]
            rw [IxCC.Src.NatMap.get?_insert_ne _ _ hne, IxCC.Src.NatMap.get?_insert_self]
          · simp only [Bool.false_eq_true, ↓reduceIte, IxCC.Fir.bindAll]
            exact IxCC.Src.NatMap.get?_insert_self _ _ _
        | true =>
          have hne : p1v ≠ p0v := by simpa [xsVar, idxVar] using hneVars
          refine ⟨?_, ?_⟩
          · simp only [↓reduceIte, IxCC.Fir.bindAll]
            exact IxCC.Src.NatMap.get?_insert_self _ _ _
          · simp only [↓reduceIte, IxCC.Fir.bindAll]
            rw [IxCC.Src.NatMap.get?_insert_ne _ _ (Ne.symm hne), IxCC.Src.NatMap.get?_insert_self]
      have hArgsLen : ∀ (vXs vIdx : Val),
          (if swapped then [vIdx, vXs] else [vXs, vIdx]).length = 2 := by
        intro vXs vIdx; cases swapped <;> rfl
      have go : ∀ (i : Nat) (elems : List Val) (v : Val),
          elems[i]? = some v →
          IxCC.Fir.evalCall P (i + 1) fid
            (if swapped then [.lit (.nat i), encodeFirList cNil cCons elems]
             else [encodeFirList cNil cCons elems, .lit (.nat i)]) = .ok v := by
        intro i
        induction i with
        | zero =>
          intro elems v hget
          cases elems with
          | nil => cases hget
          | cons hd tl =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            rw [IxCC.Fir.evalCall_of P 1 hfun]
            simp only [IxCC.Fir.callFun, hp, List.length_cons, List.length_nil, hArgsLen,
              ↓reduceIte, Sem.later, List.map, hb]
            rw [IxCC.Fir.eval]
            obtain ⟨hxs, hidx⟩ := hEnvGet (encodeFirList cNil cCons (hd :: tl)) (.lit (.nat 0))
            simp only [hidx, IxCC.Fir.Val.asCtor, hz, Option.map_some]
            cases hzArm : findCaseArm alts dOpt kZero with
            | none => simp [hzArm] at hZero
            | some c0 =>
              rw [hzArm] at hZero
              rw [evalAlts_eq_findCaseArm hzArm]
              cases c0 with
              | case x0 alts0 d0 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hZero
                obtain ⟨hx0, hArm0⟩ := hZero
                rw [hx0]
                rw [IxCC.Fir.eval]
                rw [hxs]
                simp only [encodeFirList, IxCC.Fir.Val.asCtor]
                cases hca : findCaseArm alts0 d0 cCons.key with
                | none => simp [hca] at hArm0
                | some arm0 =>
                  rw [hca] at hArm0
                  rw [evalAlts_eq_findCaseArm hca]
                  exact eval_consHeadArm hxs hArm0
              | ret _ | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | tcall _ _ | trap =>
                simp at hZero
        | succ n ih =>
          intro elems v hget
          cases elems with
          | nil => cases hget
          | cons hd tl =>
            simp only [List.getElem?_cons_succ] at hget
            rw [IxCC.Fir.evalCall_of P (n + 2) hfun]
            simp only [IxCC.Fir.callFun, hp, List.length_cons, List.length_nil, hArgsLen,
              ↓reduceIte, Sem.later, List.map, hb]
            rw [IxCC.Fir.eval]
            obtain ⟨hxs, hidx⟩ := hEnvGet (encodeFirList cNil cCons (hd :: tl)) (.lit (.nat (n + 1)))
            simp only [hidx, IxCC.Fir.Val.asCtor, hs, Option.map_some]
            cases hsArm : findCaseArm alts dOpt kSucc with
            | none => simp [hsArm] at hSucc
            | some armS =>
              rw [hsArm] at hSucc
              rw [evalAlts_eq_findCaseArm hsArm]
              cases armS with
              | bind pred rhs restS =>
                cases restS with
                | case x altsS dS =>
                  cases rhs with
                  | proj y ck idxP =>
                    cases idxP with
                    | succ _ => simp [checkListSuccArm] at hSucc
                    | zero =>
                      simp only [checkListSuccArm, hs, Option.some.injEq, Bool.and_eq_true,
                        beq_iff_eq, bne_iff_ne] at hSucc
                      obtain ⟨⟨⟨⟨hyEq, hckEq⟩, hxEq⟩, hneP⟩, hTail⟩ := hSucc
                      rw [hyEq, ← hckEq, hxEq]
                      rw [IxCC.Fir.eval]
                      · simp only [IxCC.Fir.evalRhs, IxCC.Fir.Val.asCtor, hidx, hs, Option.map_some,
                          ↓reduceIte, List.getElem?_cons_zero, IxCC.Sem.Result.ofOption]
                        rw [IxCC.Fir.eval]
                        have hxs2 : (IxCC.Src.NatMap.insert
                            (IxCC.Fir.bindAll .leaf [p0v, p1v]
                              (if swapped then [.lit (.nat (n + 1)), encodeFirList cNil cCons (hd :: tl)]
                               else [encodeFirList cNil cCons (hd :: tl), .lit (.nat (n + 1))]))
                            pred (.lit (.nat n))).get? (if swapped then p1v else p0v) =
                            some (encodeFirList cNil cCons (hd :: tl)) := by
                          rw [IxCC.Src.NatMap.get?_insert_ne _ _ (Ne.symm hneP)]
                          exact hxs
                        rw [hxs2]
                        simp only [encodeFirList, IxCC.Fir.Val.asCtor]
                        cases hca : findCaseArm altsS dS cCons.key with
                        | none => simp [hca] at hTail
                        | some armT =>
                          rw [hca] at hTail
                          rw [evalAlts_eq_findCaseArm hca]
                          exact eval_consTailArm hxs2 (IxCC.Src.NatMap.get?_insert_self _ _ _) hTail
                            (ih tl v hget)
                      · intro _ _ h; cases h
                  | prim op as =>
                    cases op with
                    | natSub =>
                      match as with
                      | [.var y, .lit (.nat 1)] =>
                        simp only [checkListSuccArm, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hSucc
                        obtain ⟨⟨⟨hyEq, hxEq⟩, hneP⟩, hTail⟩ := hSucc
                        rw [hyEq, hxEq]
                        rw [firEval_bind_natSub hidx]
                        have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
                        rw [hsub]
                        rw [IxCC.Fir.eval]
                        have hxs2 : (IxCC.Src.NatMap.insert
                            (IxCC.Fir.bindAll .leaf [p0v, p1v]
                              (if swapped then [.lit (.nat (n + 1)), encodeFirList cNil cCons (hd :: tl)]
                               else [encodeFirList cNil cCons (hd :: tl), .lit (.nat (n + 1))]))
                            pred (.lit (.nat n))).get? (if swapped then p1v else p0v) =
                            some (encodeFirList cNil cCons (hd :: tl)) := by
                          rw [IxCC.Src.NatMap.get?_insert_ne _ _ (Ne.symm hneP)]
                          exact hxs
                        rw [hxs2]
                        simp only [encodeFirList, IxCC.Fir.Val.asCtor]
                        cases hca : findCaseArm altsS dS cCons.key with
                        | none => simp [hca] at hTail
                        | some armT =>
                          rw [hca] at hTail
                          rw [evalAlts_eq_findCaseArm hca]
                          exact eval_consTailArm hxs2 (IxCC.Src.NatMap.get?_insert_self _ _ _) hTail
                            (ih tl v hget)
                      | [] | [_] | _ :: _ :: _ :: _ | [.lit _, _] | [.erased, _] | [_, .var _]
                      | [_, .erased] | [_, .lit (.str _)] | [_, .lit (.nat 0)]
                      | [_, .lit (.nat (_ + 2))] =>
                        simp [checkListSuccArm] at hSucc
                    | _ => simp [checkListSuccArm] at hSucc
                  | _ => simp [checkListSuccArm] at hSucc
                | _ => simp [checkListSuccArm] at hSucc
              | _ => simp [checkListSuccArm] at hSucc
      exact fun elems i v h => go i elems v h
    | ret _ | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | tcall _ _ | trap => simp [hb] at hchk

/-- Check that FIR function `g` in `P` is a 2-param `(fk, idx)` `FixedKeyBox` accessor that cases
`fk` on `cBoxKey`, projects `d := fk.0`, projects `xs := d.<fieldIdx>`, and tail-calls
`lookupFn` with `[xs, idx]` (or `[idx, xs]` when `swapped = true`). -/
def checkFkAccessorFir (P : Program) (g lookupFn : FunId) (cBoxKey cDataKey : CtorKey)
    (fieldIdx : Nat) (swapped : Bool := false) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    match fd.params with
    | [(fkVar, _), (idxVar, _)] =>
      fkVar != idxVar &&
      match fd.body with
      | .case scrut alts dOpt =>
        scrut == fkVar &&
        match findCaseArm alts dOpt cBoxKey with
        | some (.bind dVar (.proj fk1 ck1 0)
            (.bind xsVar (.proj d1 ck2 fIdx)
              (.tcall lfn [.var a0, .var a1]))) =>
          fk1 == fkVar && ck1 == cBoxKey && dVar != idxVar &&
          d1 == dVar && ck2 == cDataKey && fIdx == fieldIdx &&
          xsVar != idxVar && lfn == lookupFn &&
          if swapped then a0 == idxVar && a1 == xsVar else a0 == xsVar && a1 == idxVar
        | _ => false
      | _ => false
    | _ => false

/-- Generic FIR simulation for all nine `FixedIxvmPure.fk*` accessors on `encodeFirFixedKeyBox`. -/
theorem checkFkAccessorFir_sound {P : Program} {g lookupFn : FunId}
    {cBox cData cNil cCons : CtorInfo} {fieldIdx : Nat} {swapped : Bool}
    (hAcc : checkFkAccessorFir P g lookupFn cBox.key cData.key fieldIdx swapped = true)
    (hLook : checkListLookupFir P lookupFn cCons.key swapped = true)
    {fields : List Val} {restFks : List Val} {elems : List Val} {i : Nat} {v : Val}
    (hField : fields[fieldIdx]? = some (encodeFirList cNil cCons elems))
    (hElem : elems[i]? = some v) :
    IxCC.Fir.evalCall P (i + 2) g [.ctor cBox (.ctor cData fields :: restFks), .lit (.nat i)] = .ok v := by
  unfold checkFkAccessorFir at hAcc
  cases hfun : P.fun? g with
  | none => simp [hfun] at hAcc
  | some fd =>
  simp only [hfun] at hAcc
  cases hp : fd.params with
  | nil => simp [hp] at hAcc
  | cons p0 r0 =>
  cases r0 with
  | nil => simp [hp] at hAcc
  | cons p1 r1 =>
  cases r1 with
  | cons _ _ => simp [hp] at hAcc
  | nil =>
    rcases p0 with ⟨fkVar, _⟩
    rcases p1 with ⟨idxVar, _⟩
    simp only [hp] at hAcc
    cases hb : fd.body with
    | case scrut alts dOpt =>
      simp only [hb, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hAcc
      obtain ⟨hneVars, hscrut, hArm⟩ := hAcc
      rw [hscrut] at hb
      cases hfa : findCaseArm alts dOpt cBox.key with
      | none => simp [hfa] at hArm
      | some arm =>
        rw [hfa] at hArm
        cases arm with
        | bind dVar rhs1 rest1 =>
          cases rhs1 with
          | proj fk1 ck1 idx0 =>
            cases idx0 with
            | succ _ => simp at hArm
            | zero =>
              cases rest1 with
              | bind xsVar rhs2 rest2 =>
                cases rhs2 with
                | proj d1 ck2 fIdx =>
                  cases rest2 with
                  | tcall lfn as =>
                    match as with
                    | [.var a0, .var a1] =>
                      have hLookSound := checkListLookupFir_sound (cNil := cNil) hLook elems i v hElem
                      cases swapped with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                          beq_iff_eq, bne_iff_ne] at hArm hLookSound
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfk1, hck1⟩, hdne⟩, hd1⟩, hck2⟩, hfIdx⟩, hxsne⟩, hlfn⟩, ha0, ha1⟩ := hArm
                        rw [IxCC.Fir.evalCall_of P (i + 2) hfun]
                        simp only [IxCC.Fir.callFun, hp, List.length_cons, List.length_nil, ↓reduceIte,
                          Sem.later, List.map, IxCC.Fir.bindAll, hb]
                        rw [IxCC.Fir.eval]
                        have hfkGet : (IxCC.Src.NatMap.insert (IxCC.Src.NatMap.insert .leaf fkVar
                            (Val.ctor cBox (Val.ctor cData fields :: restFks))) idxVar (.lit (.nat i))).get? fkVar =
                            some (Val.ctor cBox (Val.ctor cData fields :: restFks)) := by
                          rw [IxCC.Src.NatMap.get?_insert_ne _ _ hneVars, IxCC.Src.NatMap.get?_insert_self]
                        rw [hfkGet]
                        simp only [IxCC.Fir.Val.asCtor]
                        rw [evalAlts_eq_findCaseArm hfa, hfk1, hck1, hd1, hck2, hfIdx, hlfn, ha0, ha1]
                        rw [firEval_bind_proj hfkGet rfl rfl]
                        have hdGet : (IxCC.Src.NatMap.insert
                            (IxCC.Src.NatMap.insert (IxCC.Src.NatMap.insert .leaf fkVar
                              (Val.ctor cBox (Val.ctor cData fields :: restFks))) idxVar (.lit (.nat i)))
                            dVar (Val.ctor cData fields)).get? dVar =
                            some (Val.ctor cData fields) := IxCC.Src.NatMap.get?_insert_self _ _ _
                        rw [firEval_bind_proj hdGet rfl hField, IxCC.Fir.eval_tcall]
                        have hxsGet : (IxCC.Src.NatMap.insert
                            (IxCC.Src.NatMap.insert
                              (IxCC.Src.NatMap.insert (IxCC.Src.NatMap.insert .leaf fkVar
                                (Val.ctor cBox (Val.ctor cData fields :: restFks))) idxVar (.lit (.nat i)))
                              dVar (Val.ctor cData fields))
                            xsVar (encodeFirList cNil cCons elems)).get? xsVar =
                            some (encodeFirList cNil cCons elems) := IxCC.Src.NatMap.get?_insert_self _ _ _
                        have hidxGet : (IxCC.Src.NatMap.insert
                            (IxCC.Src.NatMap.insert
                              (IxCC.Src.NatMap.insert (IxCC.Src.NatMap.insert .leaf fkVar
                                (Val.ctor cBox (Val.ctor cData fields :: restFks))) idxVar (.lit (.nat i)))
                              dVar (Val.ctor cData fields))
                            xsVar (encodeFirList cNil cCons elems)).get? idxVar =
                            some (.lit (.nat i)) := by
                          rw [IxCC.Src.NatMap.get?_insert_ne _ _ (Ne.symm hxsne),
                            IxCC.Src.NatMap.get?_insert_ne _ _ (Ne.symm hdne),
                            IxCC.Src.NatMap.get?_insert_self]
                        simp only [IxCC.Fir.evalArgs, Arg.eval, hxsGet, hidxGet,
                          IxCC.Sem.Result.ofOption, ← IxCC.Fir.run_eq]
                        exact hLookSound
                      | true =>
                        simp only [↓reduceIte, Bool.and_eq_true,
                          beq_iff_eq, bne_iff_ne] at hArm hLookSound
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfk1, hck1⟩, hdne⟩, hd1⟩, hck2⟩, hfIdx⟩, hxsne⟩, hlfn⟩, ha0, ha1⟩ := hArm
                        rw [IxCC.Fir.evalCall_of P (i + 2) hfun]
                        simp only [IxCC.Fir.callFun, hp, List.length_cons, List.length_nil, ↓reduceIte,
                          Sem.later, List.map, IxCC.Fir.bindAll, hb]
                        rw [IxCC.Fir.eval]
                        have hfkGet : (IxCC.Src.NatMap.insert (IxCC.Src.NatMap.insert .leaf fkVar
                            (Val.ctor cBox (Val.ctor cData fields :: restFks))) idxVar (.lit (.nat i))).get? fkVar =
                            some (Val.ctor cBox (Val.ctor cData fields :: restFks)) := by
                          rw [IxCC.Src.NatMap.get?_insert_ne _ _ hneVars, IxCC.Src.NatMap.get?_insert_self]
                        rw [hfkGet]
                        simp only [IxCC.Fir.Val.asCtor]
                        rw [evalAlts_eq_findCaseArm hfa, hfk1, hck1, hd1, hck2, hfIdx, hlfn, ha0, ha1]
                        rw [firEval_bind_proj hfkGet rfl rfl]
                        have hdGet : (IxCC.Src.NatMap.insert
                            (IxCC.Src.NatMap.insert (IxCC.Src.NatMap.insert .leaf fkVar
                              (Val.ctor cBox (Val.ctor cData fields :: restFks))) idxVar (.lit (.nat i)))
                            dVar (Val.ctor cData fields)).get? dVar =
                            some (Val.ctor cData fields) := IxCC.Src.NatMap.get?_insert_self _ _ _
                        rw [firEval_bind_proj hdGet rfl hField, IxCC.Fir.eval_tcall]
                        have hxsGet : (IxCC.Src.NatMap.insert
                            (IxCC.Src.NatMap.insert
                              (IxCC.Src.NatMap.insert (IxCC.Src.NatMap.insert .leaf fkVar
                                (Val.ctor cBox (Val.ctor cData fields :: restFks))) idxVar (.lit (.nat i)))
                              dVar (Val.ctor cData fields))
                            xsVar (encodeFirList cNil cCons elems)).get? xsVar =
                            some (encodeFirList cNil cCons elems) := IxCC.Src.NatMap.get?_insert_self _ _ _
                        have hidxGet : (IxCC.Src.NatMap.insert
                            (IxCC.Src.NatMap.insert
                              (IxCC.Src.NatMap.insert (IxCC.Src.NatMap.insert .leaf fkVar
                                (Val.ctor cBox (Val.ctor cData fields :: restFks))) idxVar (.lit (.nat i)))
                              dVar (Val.ctor cData fields))
                            xsVar (encodeFirList cNil cCons elems)).get? idxVar =
                            some (.lit (.nat i)) := by
                          rw [IxCC.Src.NatMap.get?_insert_ne _ _ (Ne.symm hxsne),
                            IxCC.Src.NatMap.get?_insert_ne _ _ (Ne.symm hdne),
                            IxCC.Src.NatMap.get?_insert_self]
                        simp only [IxCC.Fir.evalArgs, Arg.eval, hxsGet, hidxGet,
                          IxCC.Sem.Result.ofOption, ← IxCC.Fir.run_eq]
                        exact hLookSound
                    | [] | [_] | _ :: _ :: _ :: _ | [.lit _, _] | [.erased, _] | [_, .lit _] | [_, .erased] =>
                      simp at hArm
                  | _ => simp at hArm
                | _ => simp at hArm
              | _ => simp at hArm
          | _ => simp at hArm
        | _ => simp at hArm
    | ret _ | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | tcall _ _ | trap => simp [hb] at hAcc

/-! ## Section 4: Interprocedural `FixedKeyBox` `CallGuard` (`fixedKeyCallGuard`) -/

/-- Whether variable `x` in function `f` has shape `.data dFk` (`FixedKeyBox`). -/
def isFkVar (cert : ShapeCert) (dFk : Nat) (f : FunId) (x : IxCC.Fir.Var) : Bool :=
  decide ((cert.fn f).var x == .data dFk)

/-- Check that every argument position `i` of callee `g` whose parameter has shape `.data dFk`
receives a `.var y` that is an `fk` parameter of caller `f`. -/
def checkCallArgsFk (P : Program) (cert : ShapeCert) (dFk : Nat) (callerParams : List IxCC.Fir.Var)
    (f g : FunId) (as : List Arg) : Bool :=
  match P.fun? g with
  | none => false
  | some gd =>
    as.length == gd.params.length &&
    ((gd.params.map Prod.fst).zip as).all fun (p, a) =>
      if isFkVar cert dFk g p then
        match a with
        | .var y => callerParams.contains y && isFkVar cert dFk f y
        | _ => false
      else true

mutual
/-- Check that FIR `code` in function `f` never rebinds any `fk` parameter of `f` and forwards
`fk` parameters parametrically into every `.call` and `.tcall`. -/
def checkCodeFk (P : Program) (cert : ShapeCert) (dFk : Nat) (callerParams : List IxCC.Fir.Var)
    (f : FunId) : Code → Bool
  | .bind x (.call g as) k =>
    !(callerParams.contains x && isFkVar cert dFk f x) &&
    checkCallArgsFk P cert dFk callerParams f g as &&
    checkCodeFk P cert dFk callerParams f k
  | .bind x _ k =>
    !(callerParams.contains x && isFkVar cert dFk f x) &&
    checkCodeFk P cert dFk callerParams f k
  | .jp _ ps _ body k =>
    ps.all (fun p => !(callerParams.contains p && isFkVar cert dFk f p)) &&
    checkCodeFk P cert dFk callerParams f body &&
    checkCodeFk P cert dFk callerParams f k
  | .case _ alts dOpt =>
    checkAltsFk P cert dFk callerParams f alts &&
    match dOpt with
    | none => true
    | some d => checkCodeFk P cert dFk callerParams f d
  | .tcall g as =>
    checkCallArgsFk P cert dFk callerParams f g as
  | .ret _ | .jmp _ _ | .trap => true

def checkAltsFk (P : Program) (cert : ShapeCert) (dFk : Nat) (callerParams : List IxCC.Fir.Var)
    (f : FunId) : List Alt → Bool
  | [] => true
  | .mk _ body :: rest =>
    checkCodeFk P cert dFk callerParams f body &&
    checkAltsFk P cert dFk callerParams f rest
end

private theorem checkAltsFk_mem {P : Program} {cert : ShapeCert} {dFk : Nat}
    {callerParams : List IxCC.Fir.Var} {f : FunId} {alts : List Alt} {a : Alt}
    (h : checkAltsFk P cert dFk callerParams f alts = true) (hm : a ∈ alts) :
    checkCodeFk P cert dFk callerParams f a.body = true := by
  induction alts with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨k, body⟩
    simp only [checkAltsFk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1
    · exact ih h.2 htl

/-- Decidable whole-program parametricity check for `FixedKeyBox` (`dFk`) across all functions
in `P` (including the nine `fixed_ixvm.*` accessors, which never rebind `fk` or pass `fk` to a
list lookup). -/
def checkProgramFk (P : Program) (cert : ShapeCert) (dFk : Nat) : Bool :=
  P.funList.all fun (f, fd) =>
    let ps := fd.params.map Prod.fst
    decide ps.Nodup && checkCodeFk P cert dFk ps f fd.body

/-- Entry/call argument predicate: every parameter of `f` with shape `.data dFk` equals `vFkBox`. -/
def FkArgsAllowed (P : Program) (cert : ShapeCert) (dFk : Nat) (vFkBox : Val)
    (f : FunId) (vs : List Val) : Prop :=
  ∀ (fd : Fun), P.fun? f = some fd →
    ∀ (i : Nat) (p : IxCC.Fir.Var),
      (fd.params.map Prod.fst)[i]? = some p →
      isFkVar cert dFk f p = true →
      vs[i]? = some vFkBox

private def FkCodeSafe (P : Program) (cert : ShapeCert) (dFk : Nat) (vFkBox : Val)
    (ρ : Env) (c : Code) : Prop :=
  ∃ (f : FunId) (fd : Fun),
    P.fun? f = some fd ∧
    checkCodeFk P cert dFk (fd.params.map Prod.fst) f c = true ∧
    ∀ x, (fd.params.map Prod.fst).contains x = true →
      isFkVar cert dFk f x = true → ρ.get? x = some vFkBox

private theorem bindAll_get?_of_nodup :
    ∀ {ps : List IxCC.Fir.Var} {vs : List Val} {ρ : Env} {i : Nat} {p : IxCC.Fir.Var} {v : Val},
      ps.Nodup → ps.length = vs.length → ps[i]? = some p → vs[i]? = some v →
      (IxCC.Fir.bindAll ρ ps vs).get? p = some v
  | [], _, _, _, _, _, _, _, hp, _ => by cases hp
  | _ :: _, [], _, _, _, _, _, hlen, _, _ => by cases hlen
  | q :: ps, w :: vs, ρ, 0, p, v, hnd, hlen, hp, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
    subst hp; subst hv
    rw [List.nodup_cons] at hnd
    have hnot : q ∉ ps := hnd.1
    have hpres : ∀ (l1 : List IxCC.Fir.Var) (l2 : List Val) (env : Env),
        q ∉ l1 → (IxCC.Fir.bindAll env l1 l2).get? q = env.get? q := by
      intro l1
      induction l1 with
      | nil => intro l2 env _; cases l2 <;> rfl
      | cons a as ih =>
        intro l2 env hq
        cases l2 with
        | nil => rfl
        | cons b bs =>
          simp only [IxCC.Fir.bindAll]
          rw [ih bs _ (fun hm => hq (List.mem_cons_of_mem _ hm))]
          exact IxCC.Src.NatMap.get?_insert_ne _ _ (fun heq => hq (heq ▸ List.mem_cons_self))
    simp only [IxCC.Fir.bindAll]
    rw [hpres ps vs _ hnot, IxCC.Src.NatMap.get?_insert_self]
  | q :: ps, w :: vs, ρ, i + 1, p, v, hnd, hlen, hp, hv => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem?_cons_succ] at hp hv
    simp only [IxCC.Fir.bindAll]
    exact bindAll_get?_of_nodup hnd.2 (Nat.succ.inj hlen) hp hv

private theorem bindAll_get?_not_mem :
    ∀ {ps : List IxCC.Fir.Var} {vs : List Val} {ρ : Env} {x : IxCC.Fir.Var},
      x ∉ ps → (IxCC.Fir.bindAll ρ ps vs).get? x = ρ.get? x
  | [], _, _, _, _ => by cases ‹List Val› <;> rfl
  | _ :: _, [], _, _, _ => rfl
  | q :: ps, _ :: vs, ρ, x, hx => by
    simp only [IxCC.Fir.bindAll]
    rw [bindAll_get?_not_mem (fun hm => hx (List.mem_cons_of_mem _ hm))]
    exact IxCC.Src.NatMap.get?_insert_ne _ _ (fun heq => hx (heq ▸ List.mem_cons_self))

private theorem evalArgs_getElem? :
    ∀ {ρ : Env} {as : List Arg} {vs : List Val} {i : Nat} {a : Arg},
      IxCC.Fir.evalArgs ρ as = some vs → as[i]? = some a →
      ∃ v, vs[i]? = some v ∧ a.eval ρ = some v
  | _, [], _, _, _, _, ha => by cases ha
  | ρ, a0 :: as, vs, i, a, hev, ha => by
    simp only [IxCC.Fir.evalArgs] at hev
    cases h0 : a0.eval ρ with
    | none => simp [h0] at hev
    | some v0 =>
      rw [h0] at hev
      cases htl : IxCC.Fir.evalArgs ρ as with
      | none => simp [htl] at hev
      | some vtl =>
        simp only [htl, Option.some.injEq] at hev
        subst hev
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          exact ⟨v0, rfl, h0⟩
        | succ i' =>
          simp only [List.getElem?_cons_succ] at ha ⊢
          exact evalArgs_getElem? htl ha

private theorem fkArgsAllowed_of_checkCallArgs {P : Program} {cert : ShapeCert} {dFk : Nat}
    {vFkBox : Val} {callerParams : List IxCC.Fir.Var} {f g : FunId} {as : List Arg}
    {ρ : Env} {vs : List Val}
    (hchk : checkCallArgsFk P cert dFk callerParams f g as = true)
    (hρ : ∀ x, callerParams.contains x = true → isFkVar cert dFk f x = true → ρ.get? x = some vFkBox)
    (hev : IxCC.Fir.evalArgs ρ as = some vs) :
    FkArgsAllowed P cert dFk vFkBox g vs := by
  intro gd hgd i p hp hfk
  unfold checkCallArgsFk at hchk
  rw [hgd] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  obtain ⟨hlen, hall⟩ := hchk
  have hi : i < (gd.params.map Prod.fst).length := (List.getElem?_eq_some_iff.mp hp).1
  have hiAs : i < as.length := by simp at hi; omega
  have haGet : as[i]? = some as[i] := List.getElem?_eq_getElem hiAs
  have hmem : (p, as[i]) ∈ (gd.params.map Prod.fst).zip as := by
    refine List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; simp at hi ⊢; omega, ?_⟩
    rw [List.getElem_zip]
    exact Prod.ext ((List.getElem?_eq_some_iff.mp hp).2) rfl
  have hpair := hall (p, as[i]) hmem
  simp only [hfk, ↓reduceIte] at hpair
  cases ha : as[i] with
  | var y =>
    rw [ha] at hpair haGet
    simp only [Bool.and_eq_true] at hpair
    obtain ⟨v, hvGet, hvEval⟩ := evalArgs_getElem? hev haGet
    simp only [Arg.eval] at hvEval
    rw [hρ y hpair.1 hpair.2, Option.some.injEq] at hvEval
    rwa [hvEval]
  | lit _ | erased => rw [ha] at hpair; cases hpair

/-- **Interprocedural `FixedKeyBox` `CallGuard`**: when `checkProgramFk P cert dFk = true`,
every call to any function (including all nine bound `fixed_ixvm.*` functions) receives `vFkBox`
in every `.data dFk` parameter slot. -/
def fixedKeyCallGuard {P : Program} {cert : ShapeCert} {dFk : Nat}
    (vFkBox : Val) (hOk : checkProgramFk P cert dFk = true) :
    BigNatWholeProof.CallGuard P where
  allowed := FkArgsAllowed P cert dFk vFkBox
  safe := FkCodeSafe P cert dFk vFkBox
  start := by
    intro f fd vs hfun hsz hvslen hAllow
    have hmem : (f, fd) ∈ P.funList :=
      List.mem_filterMap.mpr ⟨f, List.mem_range.mpr hsz, by simp [hfun]⟩
    have hfOk := List.all_eq_true.mp hOk (f, fd) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfOk
    refine ⟨f, fd, hfun, hfOk.2, fun x hxMem hxFk => ?_⟩
    have hxIn : x ∈ fd.params.map Prod.fst := List.contains_iff_mem.mp hxMem
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hxIn
    have hp : (fd.params.map Prod.fst)[i]? = some x := by
      rw [List.getElem?_eq_getElem hi, hget]
    have hv : vs[i]? = some vFkBox := hAllow fd hfun i x hp hxFk
    exact bindAll_get?_of_nodup hfOk.1 (by simp [hvslen]) hp hv
  call := by
    rintro ρ x g as k vs ⟨f, fd, hfun, hchk, hρ⟩ hev
    simp only [checkCodeFk, Bool.and_eq_true] at hchk
    exact fkArgsAllowed_of_checkCallArgs hchk.1.2 hρ hev
  afterCall := by
    rintro ρ x g as k ⟨f, fd, hfun, hchk, hρ⟩ v
    simp only [checkCodeFk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨f, fd, hfun, hchk.2, fun y hyMem hyFk => ?_⟩
    have hne : y ≠ x := by
      intro heq; subst heq
      rw [hyMem, hyFk] at hchk
      cases hchk.1.1
    rw [IxCC.Src.NatMap.get?_insert_ne _ _ hne]
    exact hρ y hyMem hyFk
  bind := by
    rintro ρ x rhs k v ⟨f, fd, hfun, hchk, hρ⟩ _
    cases rhs with
    | call g as =>
      simp only [checkCodeFk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      refine ⟨f, fd, hfun, hchk.2, fun y hyMem hyFk => ?_⟩
      have hne : y ≠ x := by
        intro heq; subst heq
        rw [hyMem, hyFk] at hchk
        cases hchk.1.1
      rw [IxCC.Src.NatMap.get?_insert_ne _ _ hne]
      exact hρ y hyMem hyFk
    | prim _ _ | ctor _ _ | proj _ _ _ | arg _ =>
      simp only [checkCodeFk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      refine ⟨f, fd, hfun, hchk.2, fun y hyMem hyFk => ?_⟩
      have hne : y ≠ x := by
        intro heq; subst heq
        rw [hyMem, hyFk] at hchk
        cases hchk.1
      rw [IxCC.Src.NatMap.get?_insert_ne _ _ hne]
      exact hρ y hyMem hyFk
  join := by
    rintro ρ j ps recFlag body k ⟨f, fd, hfun, hchk, hρ⟩
    simp only [checkCodeFk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun vs => ⟨f, fd, hfun, hchk.1.2, fun y hyMem hyFk => ?_⟩,
      ⟨f, fd, hfun, hchk.2, hρ⟩⟩
    have hnotMem : y ∉ ps := by
      intro hm
      have h := hchk.1.1 y hm
      rw [hyMem, hyFk] at h
      cases h
    rw [bindAll_get?_not_mem hnotMem]
    exact hρ y hyMem hyFk
  branch := by
    rintro ρ x alts d v key fs body ⟨f, fd, hfun, hchk, hρ⟩ _ _ hmem
    unfold checkCodeFk at hchk
    simp only [Bool.and_eq_true] at hchk
    exact ⟨f, fd, hfun, checkAltsFk_mem hchk.1 hmem, hρ⟩
  fallback := by
    rintro ρ x alts body ⟨f, fd, hfun, hchk, hρ⟩
    unfold checkCodeFk at hchk
    simp only [Bool.and_eq_true] at hchk
    exact ⟨f, fd, hfun, hchk.2, hρ⟩
  tail := by
    rintro ρ g as vs ⟨f, fd, hfun, hchk, hρ⟩ hev
    exact fkArgsAllowed_of_checkCallArgs hchk hρ hev

/-! ## Section 5: Operational Contracts for `fixedIxvmOpBody` & `GuardedBoundHookCap` -/

/-- Field index (`0..8`) of each `FixedIxvmOp` inside `FixedKeyData`. -/
def opFieldIdx : FixedIxvmOp → Nat
  | .metaVal => 0
  | .node => 1
  | .id => 2
  | .lookup => 3
  | .circuit => 4
  | .tlimb => 5
  | .prepCap => 6
  | .weight => 7
  | .romWidth => 8

/-- Scalar table rows for scalar-returning `FixedIxvmOp`s. -/
def opScalarList (tbl : FlatFixedTables) : FixedIxvmOp → List Nat
  | .metaVal => tbl.metaVals
  | .id => tbl.ids
  | .weight => tbl.weights
  | .romWidth => tbl.romWidths
  | _ => []

/-- Matrix table rows for row-returning `FixedIxvmOp`s (`node`, `lookup`, `circuit`, `tlimb`,
`prepCap`). -/
def opMatrixRows (tbl : FlatFixedTables) : FixedIxvmOp → List (List Nat)
  | .node => tbl.nodes
  | .lookup => tbl.lookups
  | .circuit => tbl.circuits
  | .tlimb => tbl.tlimbs
  | .prepCap => tbl.prepCap
  | _ => []

def opIsScalar : FixedIxvmOp → Bool
  | .metaVal | .id | .weight | .romWidth => true
  | _ => false

def opIsStruct : FixedIxvmOp → Bool
  | .lookup | .circuit | .tlimb | .prepCap => true
  | _ => false

def opExpectedRowWidth : FixedIxvmOp → Nat
  | .node => 4
  | .lookup => 3
  | .circuit => 13
  | .tlimb | .prepCap => 8
  | _ => 0

def FixedKeyCtorLayout.opListNil (L : FixedKeyCtorLayout) : FixedIxvmOp → CtorInfo
  | .metaVal | .id | .weight | .romWidth => L.cNatNil
  | .node => L.cNodeNil
  | .lookup => L.cLkNil
  | .circuit => L.cCircNil
  | .tlimb | .prepCap => L.cU64Nil

def FixedKeyCtorLayout.opListCons (L : FixedKeyCtorLayout) : FixedIxvmOp → CtorInfo
  | .metaVal | .id | .weight | .romWidth => L.cNatCons
  | .node => L.cNodeCons
  | .lookup => L.cLkCons
  | .circuit => L.cCircCons
  | .tlimb | .prepCap => L.cU64Cons

def FixedKeyCtorLayout.opStructCtor (L : FixedKeyCtorLayout) : FixedIxvmOp → CtorInfo
  | .lookup => L.cLkRow
  | .circuit => L.cCircRow
  | .tlimb | .prepCap => L.cU64Bytes
  | _ => default

def FixedKeyCtorLayout.opElems (L : FixedKeyCtorLayout) (tbl : FlatFixedTables) :
    FixedIxvmOp → List Val
  | .metaVal => tbl.metaVals.map fun v => .lit (.nat v)
  | .node => tbl.nodes.map (encodeFirSysNode L.cNodes)
  | .id => tbl.ids.map fun v => .lit (.nat v)
  | .lookup => tbl.lookups.map (encodeFirRowStruct L.cLkRow)
  | .circuit => tbl.circuits.map (encodeFirRowStruct L.cCircRow)
  | .tlimb => tbl.tlimbs.map (encodeFirRowStruct L.cU64Bytes)
  | .prepCap => tbl.prepCap.map (encodeFirRowStruct L.cU64Bytes)
  | .weight => tbl.weights.map fun v => .lit (.nat v)
  | .romWidth => tbl.romWidths.map fun v => .lit (.nat v)

private theorem encodeFirFixedKeyDataFields_op (L : FixedKeyCtorLayout) (tbl : FlatFixedTables)
    (op : FixedIxvmOp) :
    (encodeFirFixedKeyDataFields L tbl)[opFieldIdx op]? =
      some (encodeFirList (L.opListNil op) (L.opListCons op) (L.opElems tbl op)) := by
  cases op <;> rfl

private theorem map_field_cast_list_getElem?_inv (xs : List Nat) (i : Nat) (rowC : Aiur.Constant GLF)
    (h : (List.map (fun v : GLF => (Value.field v : Aiur.Constant GLF))
      (List.flatMap (fun a : Nat => [(a : GLF)]) xs))[i]? = some rowC) :
    ∃ v : Nat, xs[i]? = some v ∧ (Aiur.Constant.toValue rowC : SourceValue GLF) = .field (v : GLF) := by
  rw [List.getElem?_map, flatMap_singleton_getElem?] at h
  cases hg : xs[i]? with
  | none => simp [hg] at h
  | some v =>
    simp only [hg, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨v, rfl, fieldScalar_toValue v⟩

private theorem map_row_cast_list_getElem?_inv (rs : List (List Nat)) (i : Nat)
    (rowC : Aiur.Constant GLF)
    (h : (List.map (fun r : List Nat =>
      (Value.tuple (List.map (fun v : GLF => (Value.field v : Aiur.Constant GLF))
        (List.flatMap (fun a : Nat => [(a : GLF)]) r)) : Aiur.Constant GLF)) rs)[i]? = some rowC) :
    ∃ row : List Nat, rs[i]? = some row ∧ (Aiur.Constant.toValue rowC : SourceValue GLF) = fieldRowVal row := by
  rw [List.getElem?_map] at h
  cases hg : rs[i]? with
  | none => simp [hg] at h
  | some row =>
    simp only [hg, Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨row, rfl, ?_⟩
    have hfm : ∀ l : List Nat,
        List.map (fun v : GLF => (Value.field v : Aiur.Constant GLF))
          (List.flatMap (fun a : Nat => [(a : GLF)]) l) =
        l.map (fun v : Nat => (Value.field (v : GLF) : Aiur.Constant GLF)) := by
      intro l; induction l with | nil => rfl | cons a as ih => simp [ih]
    rw [hfm]
    exact fieldRow_toValue row

private theorem valueRowsConst_scalar_inv {tbl : FlatFixedTables} {op : FixedIxvmOp}
    (hsc : opIsScalar op = true) {i : Nat} {rowC : Aiur.Constant GLF}
    (h : (op.valueRowsConst GLF tbl)[i]? = some rowC) :
    ∃ v : Nat, (opScalarList tbl op)[i]? = some v ∧
      (Aiur.Constant.toValue rowC : SourceValue GLF) = .field (v : GLF) := by
  cases op with
  | metaVal => exact map_field_cast_list_getElem?_inv tbl.metaVals i rowC h
  | id => exact map_field_cast_list_getElem?_inv tbl.ids i rowC h
  | weight => exact map_field_cast_list_getElem?_inv tbl.weights i rowC h
  | romWidth => exact map_field_cast_list_getElem?_inv tbl.romWidths i rowC h
  | node | lookup | circuit | tlimb | prepCap => cases hsc

private theorem valueRowsConst_matrix_inv {tbl : FlatFixedTables} {op : FixedIxvmOp}
    (hmat : opIsStruct op = true ∨ op = .node) {i : Nat} {rowC : Aiur.Constant GLF}
    (h : (op.valueRowsConst GLF tbl)[i]? = some rowC) :
    ∃ row : List Nat, (opMatrixRows tbl op)[i]? = some row ∧
      (Aiur.Constant.toValue rowC : SourceValue GLF) = fieldRowVal row := by
  cases op with
  | node => exact map_row_cast_list_getElem?_inv tbl.nodes i rowC h
  | lookup => exact map_row_cast_list_getElem?_inv tbl.lookups i rowC h
  | circuit => exact map_row_cast_list_getElem?_inv tbl.circuits i rowC h
  | tlimb => exact map_row_cast_list_getElem?_inv tbl.tlimbs i rowC h
  | prepCap => exact map_row_cast_list_getElem?_inv tbl.prepCap i rowC h
  | metaVal | id | weight | romWidth =>
    rcases hmat with h1 | h2 <;> cases ‹_›

private theorem scalarList_lt_pGL {tbl : FlatFixedTables} {op : FixedIxvmOp}
    (hwf : tbl.isWellFormed = true) (hsc : opIsScalar op = true) {v : Nat}
    (hv : v ∈ opScalarList tbl op) : v < FieldLower.goldilocksModulus := by
  unfold FlatFixedTables.isWellFormed at hwf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, and_assoc] at hwf
  obtain ⟨_, hMeta, _, _, _, _, hIds, _, _, _, _, _, _, _, _, _, _, _, hWt, _, hRom, _⟩ := hwf
  cases op with
  | metaVal => exact hMeta v hv
  | id => exact hIds v hv
  | weight => exact hWt v hv
  | romWidth => exact hRom v hv
  | node | lookup | circuit | tlimb | prepCap => cases hsc

private theorem matrixRows_wf {tbl : FlatFixedTables} {op : FixedIxvmOp}
    (hwf : tbl.isWellFormed = true) (hmat : opIsStruct op = true ∨ op = .node)
    {row : List Nat} (hrow : row ∈ opMatrixRows tbl op) :
    row.length = opExpectedRowWidth op ∧
    (∀ x ∈ row, x < FieldLower.goldilocksModulus) ∧
    (op = .node → row.getD 0 10 < 10) := by
  unfold FlatFixedTables.isWellFormed at hwf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, and_assoc] at hwf
  obtain ⟨_, _, _, hNodes, hNodeTag, _, _, _, hLk, _, hCirc, _, _, hTlimb, _, _, hPrep, _⟩ := hwf
  cases op with
  | node =>
    have hn := hNodes row hrow
    have ht := hNodeTag row hrow
    exact ⟨hn.1, hn.2, fun _ => ht⟩
  | lookup =>
    have hl := hLk row hrow
    exact ⟨hl.1, hl.2, fun h => by cases h⟩
  | circuit =>
    have hc := hCirc row hrow
    exact ⟨hc.1, hc.2, fun h => by cases h⟩
  | tlimb =>
    have ht := hTlimb row hrow
    exact ⟨ht.1, fun x hx => lt_trans (ht.2 x hx) (by decide : 256 < FieldLower.goldilocksModulus),
      fun h => by cases h⟩
  | prepCap =>
    have hp := hPrep row hrow
    exact ⟨hp.1, fun x hx => lt_trans (hp.2 x hx) (by decide : 256 < FieldLower.goldilocksModulus),
      fun h => by cases h⟩
  | metaVal | id | weight | romWidth =>
    rcases hmat with h1 | h2 <;> cases ‹_›

private theorem eval_wrapLimbIndex {world : World GLF}
    (agree : Agree world W (· ∈ byteNames))
    (wfDec : Gadgets.WorldHasFn world GoldilocksLimbMul.glDecodePrimName ["p"]
      GuardedGlMul.expectedGlDecodePrimBody)
    {idxVar : String} {inner : Lower.Expr} {env : Environment GLF Nat}
    {n : Nat} {wIdx r : SourceValue GLF} {h h' : Heap GLF}
    (hvar : env.find? (·.1 == idxVar) = some (idxVar, wIdx))
    (hrep : RepLimbs h n wIdx)
    (ev : EvalExpr world [] env (qualifyExprF GLF (wrapLimbIndex idxVar inner)) h r h') :
    ∃ (hm : Heap GLF),
      Heap.Extends h hm ∧
      n < FieldLower.goldilocksModulus ∧
      EvalExpr world [] (("_ok", .field 1) :: ("_fidx", .field (n : GLF)) :: env)
        (qualifyExprF GLF inner) hm r h' := by
  simp only [wrapLimbIndex, Lower.seqE, Lower.callE, Lower.vE, Lower.litE, qualifyExprF,
    Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyName, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map_cons, List.map_nil, Option.map_some, Nat.cast_one] at ev
  obtain ⟨vOk, vIdx, hm, evDec, evSeq⟩ := Gadgets.evalExpr_let_tuple2_inv ev
  obtain ⟨wa, hDec, evIdxVar, calDec⟩ := Gadgets.evalExpr_call1_inv evDec
  obtain ⟨hEq, rfl⟩ := Gadgets.evalExpr_var_inv evIdxVar
  rw [hvar, Option.some.injEq, Prod.mk.injEq] at hEq
  obtain ⟨_, rfl⟩ := hEq
  obtain ⟨_, hAssert, evAssert, evInner⟩ := Gadgets.evalExpr_let_wildcard_inv evSeq
  obtain ⟨vl, vr, hMidA, evL, evR, hEqLR, _⟩ := Gadgets.evalExpr_assertEq_inv evAssert
  obtain ⟨hLvar, rfl⟩ := Gadgets.evalExpr_var_inv evL
  simp only [List.find?_cons, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
    true_and] at hLvar
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv evR
  subst hLvar; subst hEqLR
  have hdec := GlLimbPrimProof.decodePrim_result_world agree wfDec hrep calDec
  rcases hdec with hZero | ⟨hlt, hGood⟩
  · simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq] at hZero
    have h10 : ((1 : GLF).val) = ((0 : GLF).val) := congrArg ZMod.val hZero.1
    exact absurd h10 (by decide)
  · simp only [Value.tuple.injEq, List.cons.injEq, true_and, and_true] at hGood
    subst hGood
    exact ⟨_, calDec.heap_extends, hlt, evInner⟩

private theorem glf_nat_ne_of_lt {a b : Nat} (ha : a < 10) (hb : b < 10) (hne : a ≠ b) :
    (a : GLF) ≠ (b : GLF) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [zmod_val_natCast_of_lt (lt_trans ha (by decide)),
      zmod_val_natCast_of_lt (lt_trans hb (by decide))] at hv
  exact hne hv

private theorem selectArm_node_step {world : World GLF} {h : Heap GLF} {tag k : Nat}
    (htag : tag < 10) (hk : k < 9) (hne : k ≠ tag) {body : Aiur.Generic.Expr GLF}
    {rest : List (Generic.Pattern GLF × Aiur.Generic.Expr GLF)}
    {res : Option (Environment GLF Nat × Aiur.Generic.Expr GLF)}
    (hsel : SourceSemantics.selectArm world [] h (.field (tag : GLF))
      ((Generic.Pattern.literal (k : GLF), body) :: rest) = .ok res) :
    SourceSemantics.selectArm world [] h (.field (tag : GLF)) rest = .ok res := by
  have hneF : (k : GLF) ≠ (tag : GLF) := glf_nat_ne_of_lt (by omega) htag hne
  unfold SourceSemantics.selectArm at hsel
  simpa [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hneF,
    bind, Except.bind, pure, Except.pure] using hsel

private theorem selectArm_node_hit {world : World GLF} {h : Heap GLF} {tag : Nat}
    {body : Aiur.Generic.Expr GLF} {rest : List (Generic.Pattern GLF × Aiur.Generic.Expr GLF)}
    {bs : Environment GLF Nat} {chosen : Aiur.Generic.Expr GLF}
    (hsel : SourceSemantics.selectArm world [] h (.field (tag : GLF))
      ((Generic.Pattern.literal (tag : GLF), body) :: rest) = .ok (some (bs, chosen))) :
    bs = [] ∧ chosen = body := by
  unfold SourceSemantics.selectArm at hsel
  simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, beq_self_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
    Prod.mk.injEq] at hsel
  exact ⟨hsel.1.symm, hsel.2.symm⟩

private theorem selectArm_node_wild {world : World GLF} {h : Heap GLF} {v : SourceValue GLF}
    {body : Aiur.Generic.Expr GLF} {rest : List (Generic.Pattern GLF × Aiur.Generic.Expr GLF)}
    {bs : Environment GLF Nat} {chosen : Aiur.Generic.Expr GLF}
    (hsel : SourceSemantics.selectArm world [] h v
      ((Generic.Pattern.wildcard, body) :: rest) = .ok (some (bs, chosen))) :
    bs = [] ∧ chosen = body := by
  unfold SourceSemantics.selectArm at hsel
  simp only [World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
  exact ⟨hsel.1.symm, hsel.2.symm⟩

private theorem selectArm_node_tag {world : World GLF} {h : Heap GLF} {tag : Nat}
    (htag : tag < 10)
    {arms : List FixedNodeArm} {bodyOf : FixedNodeArm → Aiur.Generic.Expr GLF}
    (hlen : arms.length = 10)
    (hcidx : ∀ (k : Nat) (a : FixedNodeArm), arms[k]? = some a → a.cidx = k)
    {bs : Environment GLF Nat} {chosen : Aiur.Generic.Expr GLF}
    (hsel : SourceSemantics.selectArm world [] h (.field (tag : GLF))
      (arms.map fun a =>
        ((if a.cidx < 9 then Generic.Pattern.literal (a.cidx : GLF) else Generic.Pattern.wildcard),
          bodyOf a)) = .ok (some (bs, chosen))) :
    bs = [] ∧ ∃ a, arms[tag]? = some a ∧ chosen = bodyOf a := by
  match arms, hlen with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9], _ =>
  have hc0 : a0.cidx = 0 := hcidx 0 a0 rfl
  have hc1 : a1.cidx = 1 := hcidx 1 a1 rfl
  have hc2 : a2.cidx = 2 := hcidx 2 a2 rfl
  have hc3 : a3.cidx = 3 := hcidx 3 a3 rfl
  have hc4 : a4.cidx = 4 := hcidx 4 a4 rfl
  have hc5 : a5.cidx = 5 := hcidx 5 a5 rfl
  have hc6 : a6.cidx = 6 := hcidx 6 a6 rfl
  have hc7 : a7.cidx = 7 := hcidx 7 a7 rfl
  have hc8 : a8.cidx = 8 := hcidx 8 a8 rfl
  have hc9 : a9.cidx = 9 := hcidx 9 a9 rfl
  simp only [List.map_cons, List.map_nil, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9,
    Nat.reduceLT, ↓reduceIte] at hsel
  match tag, htag with
  | 0, _ =>
    obtain ⟨rfl, rfl⟩ := selectArm_node_hit hsel
    exact ⟨rfl, a0, rfl, rfl⟩
  | 1, _ =>
    have h1 := selectArm_node_step (by omega) (by omega) (by omega) hsel
    obtain ⟨rfl, rfl⟩ := selectArm_node_hit h1
    exact ⟨rfl, a1, rfl, rfl⟩
  | 2, _ =>
    have h1 := selectArm_node_step (by omega) (by omega) (by omega) hsel
    have h2 := selectArm_node_step (by omega) (by omega) (by omega) h1
    obtain ⟨rfl, rfl⟩ := selectArm_node_hit h2
    exact ⟨rfl, a2, rfl, rfl⟩
  | 3, _ =>
    have h1 := selectArm_node_step (by omega) (by omega) (by omega) hsel
    have h2 := selectArm_node_step (by omega) (by omega) (by omega) h1
    have h3 := selectArm_node_step (by omega) (by omega) (by omega) h2
    obtain ⟨rfl, rfl⟩ := selectArm_node_hit h3
    exact ⟨rfl, a3, rfl, rfl⟩
  | 4, _ =>
    have h1 := selectArm_node_step (by omega) (by omega) (by omega) hsel
    have h2 := selectArm_node_step (by omega) (by omega) (by omega) h1
    have h3 := selectArm_node_step (by omega) (by omega) (by omega) h2
    have h4 := selectArm_node_step (by omega) (by omega) (by omega) h3
    obtain ⟨rfl, rfl⟩ := selectArm_node_hit h4
    exact ⟨rfl, a4, rfl, rfl⟩
  | 5, _ =>
    have h1 := selectArm_node_step (by omega) (by omega) (by omega) hsel
    have h2 := selectArm_node_step (by omega) (by omega) (by omega) h1
    have h3 := selectArm_node_step (by omega) (by omega) (by omega) h2
    have h4 := selectArm_node_step (by omega) (by omega) (by omega) h3
    have h5 := selectArm_node_step (by omega) (by omega) (by omega) h4
    obtain ⟨rfl, rfl⟩ := selectArm_node_hit h5
    exact ⟨rfl, a5, rfl, rfl⟩
  | 6, _ =>
    have h1 := selectArm_node_step (by omega) (by omega) (by omega) hsel
    have h2 := selectArm_node_step (by omega) (by omega) (by omega) h1
    have h3 := selectArm_node_step (by omega) (by omega) (by omega) h2
    have h4 := selectArm_node_step (by omega) (by omega) (by omega) h3
    have h5 := selectArm_node_step (by omega) (by omega) (by omega) h4
    have h6 := selectArm_node_step (by omega) (by omega) (by omega) h5
    obtain ⟨rfl, rfl⟩ := selectArm_node_hit h6
    exact ⟨rfl, a6, rfl, rfl⟩
  | 7, _ =>
    have h1 := selectArm_node_step (by omega) (by omega) (by omega) hsel
    have h2 := selectArm_node_step (by omega) (by omega) (by omega) h1
    have h3 := selectArm_node_step (by omega) (by omega) (by omega) h2
    have h4 := selectArm_node_step (by omega) (by omega) (by omega) h3
    have h5 := selectArm_node_step (by omega) (by omega) (by omega) h4
    have h6 := selectArm_node_step (by omega) (by omega) (by omega) h5
    have h7 := selectArm_node_step (by omega) (by omega) (by omega) h6
    obtain ⟨rfl, rfl⟩ := selectArm_node_hit h7
    exact ⟨rfl, a7, rfl, rfl⟩
  | 8, _ =>
    have h1 := selectArm_node_step (by omega) (by omega) (by omega) hsel
    have h2 := selectArm_node_step (by omega) (by omega) (by omega) h1
    have h3 := selectArm_node_step (by omega) (by omega) (by omega) h2
    have h4 := selectArm_node_step (by omega) (by omega) (by omega) h3
    have h5 := selectArm_node_step (by omega) (by omega) (by omega) h4
    have h6 := selectArm_node_step (by omega) (by omega) (by omega) h5
    have h7 := selectArm_node_step (by omega) (by omega) (by omega) h6
    have h8 := selectArm_node_step (by omega) (by omega) (by omega) h7
    obtain ⟨rfl, rfl⟩ := selectArm_node_hit h8
    exact ⟨rfl, a8, rfl, rfl⟩
  | 9, _ =>
    have h1 := selectArm_node_step (by omega) (by omega) (by omega) hsel
    have h2 := selectArm_node_step (by omega) (by omega) (by omega) h1
    have h3 := selectArm_node_step (by omega) (by omega) (by omega) h2
    have h4 := selectArm_node_step (by omega) (by omega) (by omega) h3
    have h5 := selectArm_node_step (by omega) (by omega) (by omega) h4
    have h6 := selectArm_node_step (by omega) (by omega) (by omega) h5
    have h7 := selectArm_node_step (by omega) (by omega) (by omega) h6
    have h8 := selectArm_node_step (by omega) (by omega) (by omega) h7
    have h9 := selectArm_node_step (by omega) (by omega) (by omega) h8
    obtain ⟨rfl, rfl⟩ := selectArm_node_wild h9
    exact ⟨rfl, a9, rfl, rfl⟩

/-- Witness for one compiled `fixed_ixvm.*` function in `P` and `fns`. -/
structure FixedIxvmWit where
  binding : FixedIxvmBinding
  lookupFn : FunId
  /-- Target output data declaration ID (used for `.struct` and `.node` return targets). -/
  outDataId : Nat := 0
  /-- Target output constructor index in `P.ctors` (used for `.struct` return targets). -/
  outCtorIdx : Nat := 0
  /-- Target output constructor index inside `D.ctors` (used for `.struct` return targets). -/
  outDataCtorIdx : Nat := 0
  /-- For `.node`: 10 pairs `(dataCtorIdx, progCtorIdx)` for `SysNode` tags `0..9`. -/
  nodeCtorIdxs : List (Nat × Nat) := []
  deriving BEq, DecidableEq, Repr, Inhabited

private theorem btvr_of_fieldRepFitsVal_field {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {h : Heap GLF} {r : BigRep} {v : Nat}
    (hf : fieldRepFitsVal .field r v = true) :
    BTVR P cert plan (bigFast P cert) h r (.lit (.nat v)) (.field (v : GLF)) := by
  unfold fieldRepFitsVal at hf
  simp only [beq_self_eq_true, ↓reduceIte] at hf
  cases r with
  | bigNat => cases hf
  | base br =>
    cases br with
    | nat b => exact BTVR.nat (decide_eq_true_eq.mp hf)
    | w8 => exact BTVR.w8 (decide_eq_true_eq.mp hf)
    | w16 => exact BTVR.w16 (decide_eq_true_eq.mp hf)
    | irr | w32 | w64 | «enum» _ | data _ | obj => cases hf

/-- Check that every column `j < fl.length` of row `row` (starting at `offset`) fits its lowered
`fieldTypes[j]` and BigNat data field representation. -/
def checkRowFitsDataFields (plan : BigNatPlan) (fast : BigNatLower.FastRepEnv) (d ci offset : Nat)
    (fl : List Shape) (fts : List Lower.Ty) (row : List Nat) : Bool :=
  (List.range fl.length).all fun j =>
    match fl[j]?, fts[j]?, row[offset + j]? with
    | some sh, some ft, some v => fieldRepFitsVal ft (bigDataFieldRep plan fast d ci j sh) v
    | _, _, _ => false

private theorem checkRowFitsDataFields_spec {plan : BigNatPlan} {fast : BigNatLower.FastRepEnv}
    {d ci offset : Nat} {fl : List Shape} {fts : List Lower.Ty} {row : List Nat}
    (h : checkRowFitsDataFields plan fast d ci offset fl fts row = true)
    {j : Nat} {sh : Shape} {ft : Lower.Ty} {v : Nat}
    (hsh : fl[j]? = some sh) (hft : fts[j]? = some ft) (hv : row[offset + j]? = some v) :
    fieldRepFitsVal ft (bigDataFieldRep plan fast d ci j sh) v = true := by
  have hj : j < fl.length := (List.getElem?_eq_some_iff.mp hsh).1
  have h1 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simpa [hsh, hft, hv] using h1

/-- Check the return target of a `FixedIxvmWit` against `P`, `cert`, `plan`, `L`, and `tbl`. -/
def checkFixedRetTarget (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (L : FixedKeyCtorLayout) (tbl : FlatFixedTables) (w : FixedIxvmWit) : Bool :=
  let fast := bigFast P cert
  let retR := retBigRep cert plan fast w.binding.funId
  match w.binding.retTarget with
  | .scalar ty =>
    opIsScalar w.binding.op &&
    if ty == .field then
      (opScalarList tbl w.binding.op).all fun v => fieldRepFitsVal .field retR v
    else
      retR == .bigNat
  | .struct t =>
    let cOut := L.opStructCtor w.binding.op
    opIsStruct w.binding.op &&
    (retR == .base (.data w.outDataId)) &&
    (fast.isPtrData w.outDataId == t.boxed) &&
    (qualifyName t.enumName == dataQName w.outDataId) &&
    (t.ctorName == ctorNameOf w.outCtorIdx cOut.key) &&
    (t.fieldTypes.length == opExpectedRowWidth w.binding.op) &&
    match cert.data? w.outDataId, P.ctors[w.outCtorIdx]? with
    | some D, some entry =>
      match D.ctors[w.outDataCtorIdx]? with
      | some (ck, fl) =>
        (ck == cOut.key) && (entry.key == cOut.key) &&
        (fl.length == entry.arity) && (t.fieldTypes.length == entry.arity) &&
        (opMatrixRows tbl w.binding.op).all fun row =>
          checkRowFitsDataFields plan fast w.outDataId w.outDataCtorIdx 0 fl t.fieldTypes row
      | none => false
    | _, _ => false
  | .node t =>
    (w.binding.op == .node) &&
    (retR == .base (.data w.outDataId)) &&
    (fast.isPtrData w.outDataId == t.boxed) &&
    (qualifyName t.enumName == dataQName w.outDataId) &&
    (t.arms.length == 10) && (L.cNodes.length == 10) && (w.nodeCtorIdxs.length == 10) &&
    match cert.data? w.outDataId with
    | some D =>
      (List.range 10).all fun k =>
        match t.arms[k]?, L.cNodes[k]?, w.nodeCtorIdxs[k]?, sysNodeCtorArity k with
        | some arm, some cNode, some (ci, idx), some arity =>
          (arm.cidx == k) &&
          (arm.fieldTypes.length == arity) &&
          (arm.ctorName == ctorNameOf idx cNode.key) &&
          match D.ctors[ci]?, P.ctors[idx]? with
          | some (ck, fl), some entry =>
            (ck == cNode.key) && (entry.key == cNode.key) &&
            (fl.length == entry.arity) && (arm.fieldTypes.length == entry.arity) &&
            tbl.nodes.all fun row =>
              if row.getD 0 10 == k then
                checkRowFitsDataFields plan fast w.outDataId ci 1 fl arm.fieldTypes row
              else true
          | _, _ => false
        | _, _, _, _ => false
    | none => false

/-- Decidable soundness check for one `FixedIxvmWit`. -/
def checkFixedIxvmWit (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (L : FixedKeyCtorLayout) (tbl : FlatFixedTables) (fns : List Fn) (w : FixedIxvmWit) : Bool :=
  let fast := bigFast P cert
  (w.binding.fnName == funName w.binding.funId) &&
  ((checkFkAccessorFir P w.binding.funId w.lookupFn L.cFkBox.key L.cFkData.key (opFieldIdx w.binding.op) false &&
    checkListLookupFir P w.lookupFn (L.opListCons w.binding.op).key false) ||
   (checkFkAccessorFir P w.binding.funId w.lookupFn L.cFkBox.key L.cFkData.key (opFieldIdx w.binding.op) true &&
    checkListLookupFir P w.lookupFn (L.opListCons w.binding.op).key true)) &&
  checkFixedRetTarget P cert plan L tbl w &&
  (match P.fun? w.binding.funId with
   | some fd =>
     match fd.params with
     | [(pFk, _), (pIdx, _)] =>
       isFkVar cert L.dFk w.binding.funId pFk &&
       let rIdx := BigNatWholeProof.varBigRep cert plan fast w.binding.funId pIdx
       if w.binding.idxIsLimbs then rIdx == .bigNat else rIdx.isFieldNat
     | _ => false
   | none => false) &&
  match fns.find? (·.name == w.binding.fnName) with
  | some fnDef =>
    match fnDef.params with
    | [(fkVar, _), (idxVar, _)] =>
      (fkVar != idxVar) && (idxVar != "_fv") && (idxVar != "_frow") &&
      (idxVar != "_ok") && (idxVar != "_fidx") &&
      (fnDef.body == fixedIxvmOpBody w.binding idxVar)
    | _ => false
  | none => false

private theorem eval_fixedIxvmOpCore_sound {world : World GLF} {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {L : FixedKeyCtorLayout} {tbl : FlatFixedTables} {w : FixedIxvmWit}
    (agree : Agree world W (· ∈ byteNames))
    (kernel : KernelPrimContracts world)
    (fc : FixedIxvmContracts world tbl)
    (hRet : checkFixedRetTarget P cert plan L tbl w = true)
    {idxName : String} {env : Environment GLF Nat} {n : Nat} {h h' : Heap GLF} {r : SourceValue GLF}
    (_hneIdx : idxName ≠ "_fv" ∧ idxName ≠ "_frow")
    (hvar : env.find? (·.1 == idxName) = some (idxName, .field (n : GLF)))
    (hnLt : n < FieldLower.goldilocksModulus)
    (ev : EvalExpr world [] env (qualifyExprF GLF (fixedIxvmOpCore w.binding (vE idxName))) h r h') :
    ∃ vOut : Val,
      (L.opElems tbl w.binding.op)[n]? = some vOut ∧
      n < w.binding.op.rowCount tbl ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) w.binding.funId)
        vOut r := by
  have hwf := fc.wf
  have hvalN : (n : GLF).val = n := zmod_val_natCast_of_lt hnLt
  have hqGet : qualifyName w.binding.op.qGetterName = w.binding.op.qGetterName := by
    cases w.binding.op <;> rfl
  unfold fixedIxvmOpCore at ev
  unfold checkFixedRetTarget at hRet
  cases hrt : w.binding.retTarget with
  | scalar ty =>
    rw [hrt] at ev hRet
    simp only [Bool.and_eq_true] at hRet
    obtain ⟨hsc, hfit⟩ := hRet
    by_cases htyF : (ty == .field) = true
    · simp only [htyF, ↓reduceIte, Lower.callE, Lower.vE, qualifyExprF, Lower.qualifyExpr,
        Generic.Expr.map, List.map_cons, List.map_nil, Option.map_some, hqGet] at ev hfit
      obtain ⟨va, _, evVar, calGet⟩ := Gadgets.evalExpr_call1_inv ev
      obtain ⟨hEq, rfl⟩ := Gadgets.evalExpr_var_inv evVar
      rw [hvar, Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨_, rfl⟩ := hEq
      obtain ⟨rfl, hcnt, rowC, hget, rfl⟩ := fc.get_spec w.binding.op _ _ _ _ calGet
      rw [hvalN] at hcnt hget
      obtain ⟨v, hv, hvEq⟩ := valueRowsConst_scalar_inv hsc hget
      rw [hvEq]
      have hvMem : v ∈ opScalarList tbl w.binding.op := List.mem_of_getElem? hv
      have hfitV : fieldRepFitsVal .field (retBigRep cert plan (bigFast P cert) w.binding.funId) v = true :=
        List.all_eq_true.mp hfit v hvMem
      have hbtvr := btvr_of_fieldRepFitsVal_field (P := P) (cert := cert) (plan := plan) (h := h') hfitV
      refine ⟨.lit (.nat v), ?_, hcnt, hbtvr⟩
      cases hop : w.binding.op with
      | metaVal | id | weight | romWidth =>
        rw [hop] at hv
        simpa [FixedKeyCtorLayout.opElems, opScalarList, List.getElem?_map, hv]
      | node | lookup | circuit | tlimb | prepCap => rw [hop] at hsc; cases hsc
    · simp only [htyF, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Lower.letE, Lower.callE,
        Lower.vE, qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map,
        Generic.Pattern.map, List.map_cons, List.map_nil, Option.map_some, hqGet] at ev hfit
      obtain ⟨wRow, hm, evLookup, evEnc⟩ := Gadgets.evalExpr_let_bind_inv ev
      obtain ⟨va, _, evVar, calGet⟩ := Gadgets.evalExpr_call1_inv evLookup
      obtain ⟨hEq, rfl⟩ := Gadgets.evalExpr_var_inv evVar
      rw [hvar, Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨_, rfl⟩ := hEq
      obtain ⟨rfl, hcnt, rowC, hget, rfl⟩ := fc.get_spec w.binding.op _ _ _ _ calGet
      rw [hvalN] at hcnt hget
      obtain ⟨v, hv, hvEq⟩ := valueRowsConst_scalar_inv hsc hget
      rw [hvEq] at evEnc
      have hvLt : v < FieldLower.goldilocksModulus := scalarList_lt_pGL hwf hsc (List.mem_of_getElem? hv)
      obtain ⟨_, hlimbs⟩ := fastEncodeVar_world agree kernel (varName := "_fv") (v := (v : GLF))
        (by simp) evEnc
      rw [zmod_val_natCast_of_lt hvLt] at hlimbs
      refine ⟨.lit (.nat v), ?_, hcnt, ?_⟩
      · cases hop : w.binding.op with
        | metaVal | id | weight | romWidth =>
          rw [hop] at hv
          simpa [FixedKeyCtorLayout.opElems, opScalarList, List.getElem?_map, hv]
        | node | lookup | circuit | tlimb | prepCap => rw [hop] at hsc; cases hsc
      · rw [hfit]
        exact BTVR.bigNat hlimbs.toRepLimbs
  | struct t =>
    rw [hrt] at ev hRet
    simp only [Lower.letE, Lower.callE, Lower.vE, qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat,
      Generic.Expr.map, Generic.Pattern.map, List.map_cons, List.map_nil, Option.map_some,
      hqGet] at ev
    obtain ⟨wRow, hm, evLookup, evBuild⟩ := Gadgets.evalExpr_let_bind_inv ev
    obtain ⟨va, _, evVar, calGet⟩ := Gadgets.evalExpr_call1_inv evLookup
    obtain ⟨hEq, rfl⟩ := Gadgets.evalExpr_var_inv evVar
    rw [hvar, Option.some.injEq, Prod.mk.injEq] at hEq
    obtain ⟨_, rfl⟩ := hEq
    obtain ⟨rfl, hcnt, rowC, hget, rfl⟩ := fc.get_spec w.binding.op _ _ _ _ calGet
    rw [hvalN] at hcnt hget
    simp only [Bool.and_eq_true, beq_iff_eq] at hRet
    obtain ⟨⟨⟨⟨⟨⟨hst, hretEq⟩, hptr⟩, hEnum⟩, hCtor⟩, hWidth⟩, hData⟩ := hRet
    obtain ⟨row, hrow, hrowEq⟩ := valueRowsConst_matrix_inv (Or.inl hst) hget
    rw [hrowEq] at evBuild
    have ⟨hrowLen, hrowLt, _⟩ := matrixRows_wf hwf (Or.inl hst) (List.mem_of_getElem? hrow)
    cases hd : cert.data? w.outDataId with
    | none => simp [hd] at hData
    | some D =>
    cases hp : P.ctors[w.outCtorIdx]? with
    | none => simp [hd, hp] at hData
    | some entry =>
    simp only [hd, hp] at hData
    cases hdc : D.ctors[w.outDataCtorIdx]? with
    | none => simp [hdc] at hData
    | some pair =>
    rcases pair with ⟨ck, fl⟩
    simp only [hdc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hData
    obtain ⟨⟨⟨⟨hck, hentry⟩, hflen⟩, hftLen⟩, hAllRows⟩ := hData
    have hRowFit := hAllRows row (List.mem_of_getElem? hrow)
    obtain ⟨_, hbtvr⟩ := eval_buildCtorFromRow_btvr (P := P) (cert := cert) (plan := plan)
      (d := w.outDataId) (ci := w.outDataCtorIdx) (idx := w.outCtorIdx)
      (c := L.opStructCtor w.binding.op) agree kernel hptr hd (hck ▸ hdc) hp hentry hflen hftLen
      hEnum hCtor (by omega) hrowLt
      (fun j sh ft v hsh hft hv => checkRowFitsDataFields_spec hRowFit hsh hft hv)
      (by simp) evBuild
    have htake : (row.drop 0).take t.fieldTypes.length = row := by
      simp [List.take_of_length_le (by omega : row.length ≤ t.fieldTypes.length)]
    rw [htake] at hbtvr
    refine ⟨encodeFirRowStruct (L.opStructCtor w.binding.op) row, ?_, hcnt, hretEq ▸ hbtvr⟩
    cases hop : w.binding.op with
    | lookup | circuit | tlimb | prepCap =>
      rw [hop] at hrow
      simp only [opMatrixRows] at hrow
      simp only [FixedKeyCtorLayout.opElems, FixedKeyCtorLayout.opStructCtor,
        List.getElem?_map, hrow, Option.map_some]
    | metaVal | node | id | weight | romWidth => rw [hop] at hst; cases hst
  | node t =>
    rw [hrt] at ev hRet
    simp only [Bool.and_eq_true, beq_iff_eq] at hRet
    obtain ⟨⟨⟨⟨⟨⟨⟨hopNode, hretEq⟩, hptr⟩, hEnum⟩, hArmsLen⟩, hNodesLen⟩, hIdxsLen⟩, hData⟩ := hRet
    have hopEq : w.binding.op = .node := by
      cases h : w.binding.op <;> first | rfl | (rw [h] at hopNode; exact absurd hopNode (by decide))
    cases hd : cert.data? w.outDataId with
    | none => simp [hd] at hData
    | some D =>
    simp only [hd, List.all_eq_true] at hData
    simp only [Lower.letE, Lower.callE, Lower.vE, Lower.matchE, qualifyExprF, Lower.qualifyExpr,
      Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map, List.map_cons, List.map_nil,
      Option.map_some, hqGet] at ev
    obtain ⟨wRow, hm, evLookup, evMatch⟩ := Gadgets.evalExpr_let_bind_inv ev
    obtain ⟨va, _, evVar, calGet⟩ := Gadgets.evalExpr_call1_inv evLookup
    obtain ⟨hEq, rfl⟩ := Gadgets.evalExpr_var_inv evVar
    rw [hvar, Option.some.injEq, Prod.mk.injEq] at hEq
    obtain ⟨_, rfl⟩ := hEq
    obtain ⟨rfl, hcnt, rowC, hget, rfl⟩ := fc.get_spec w.binding.op _ _ _ _ calGet
    rw [hvalN] at hcnt hget
    obtain ⟨row, hrow, hrowEq⟩ := valueRowsConst_matrix_inv (Or.inr hopEq) hget
    rw [hrowEq] at evMatch
    have ⟨hrowLen, hrowLt, htagLt⟩ := matrixRows_wf hwf (Or.inr hopEq) (List.mem_of_getElem? hrow)
    have hrowLen4 : row.length = 4 := by rw [hopEq] at hrowLen; exact hrowLen
    have htagLt10 : row.getD 0 10 < 10 := htagLt hopEq
    match row, hrowLen4, hrow, hrowEq, hrowLt, htagLt10 with
    | [tag, f1, f2, f3], _, hrow, hrowEq, hrowLt, htagLt10 =>
    have htag : tag < 10 := by simpa using htagLt10
    obtain ⟨vTag, _, bs, chosen, evIdx0, hsel, evBody⟩ := Blake3Spec.evalExpr_match_inv evMatch
    obtain ⟨vt, evFrowVar, hproj0⟩ := Gadgets.evalExpr_index_inv evIdx0
    obtain ⟨hFrowEq, rfl⟩ := Gadgets.evalExpr_var_inv evFrowVar
    simp only [List.find?_cons, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
      true_and] at hFrowEq
    subst hFrowEq
    simp only [fieldRowVal, List.map_cons, projectValue, List.getElem?_cons_zero,
      pure, Except.pure, Except.ok.injEq] at hproj0
    subst hproj0
    have hcidx : ∀ (k : Nat) (a : FixedNodeArm), t.arms[k]? = some a → a.cidx = k := by
      intro k a hk
      have hk10 : k < 10 := by
        have := (List.getElem?_eq_some_iff.mp hk).1
        omega
      have hkOk := hData k (List.mem_range.mpr hk10)
      rw [hk] at hkOk
      cases hcn : L.cNodes[k]? with
      | none => simp [hcn] at hkOk
      | some cNode =>
      cases hci : w.nodeCtorIdxs[k]? with
      | none => simp [hcn, hci] at hkOk
      | some pair =>
      rcases pair with ⟨ci, idx⟩
      cases har : sysNodeCtorArity k with
      | none => simp [hcn, hci, har] at hkOk
      | some arity =>
        simp only [hcn, hci, har, Bool.and_eq_true, beq_iff_eq] at hkOk
        exact hkOk.1.1.1
    have hselMap : (List.map (fun arm => (Generic.Pattern.map Nat.cast arm.1, Generic.Expr.map Nat.cast arm.2))
        (List.map (fun arm => (Lower.qualifyPat arm.1, Lower.qualifyExpr arm.2))
          (List.map (fun a => (if a.cidx < 9 then Generic.Pattern.literal a.cidx else Generic.Pattern.wildcard,
            buildCtorFromRow t.enumName a.ctorName t.boxed 1 a.fieldTypes)) t.arms))) =
        t.arms.map (fun a =>
          ((if a.cidx < 9 then Generic.Pattern.literal (a.cidx : GLF) else Generic.Pattern.wildcard),
            qualifyExprF GLF (buildCtorFromRow t.enumName a.ctorName t.boxed 1 a.fieldTypes))) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro a _
      by_cases hlt9 : a.cidx < 9
      · simp [hlt9, Lower.qualifyPat, Generic.Pattern.map, qualifyExprF]
      · simp [hlt9, Lower.qualifyPat, Generic.Pattern.map, qualifyExprF]
    rw [hselMap] at hsel
    obtain ⟨rfl, arm, harmGet, rfl⟩ := selectArm_node_tag htag hArmsLen hcidx hsel
    have hTagOk := hData tag (List.mem_range.mpr htag)
    rw [harmGet] at hTagOk
    cases hcn : L.cNodes[tag]? with
    | none => simp [hcn] at hTagOk
    | some cNode =>
    cases hci : w.nodeCtorIdxs[tag]? with
    | none => simp [hcn, hci] at hTagOk
    | some pair =>
    rcases pair with ⟨ci, idx⟩
    cases har : sysNodeCtorArity tag with
    | none => simp [hcn, hci, har] at hTagOk
    | some arity =>
      simp only [hcn, hci, har, Bool.and_eq_true, beq_iff_eq] at hTagOk
      obtain ⟨⟨⟨_, harmLen⟩, harmCtor⟩, hDC⟩ := hTagOk
      cases hdc : D.ctors[ci]? with
      | none => simp [hdc] at hDC
      | some dpair =>
      rcases dpair with ⟨ck, fl⟩
      cases hpc : P.ctors[idx]? with
      | none => simp [hdc, hpc] at hDC
      | some entry =>
        simp only [hdc, hpc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hDC
        obtain ⟨⟨⟨⟨hck, hentry⟩, hflen⟩, hftLen⟩, hAllNodes⟩ := hDC
        have hNodeMem : [tag, f1, f2, f3] ∈ tbl.nodes := by
          rw [hopEq] at hrow
          exact List.mem_of_getElem? hrow
        have hRowFit := hAllNodes [tag, f1, f2, f3] hNodeMem
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, beq_self_eq_true,
          ↓reduceIte] at hRowFit
        have harLe3 : arity ≤ 3 := by
          match tag, htag, har with
          | 0, _, h => cases h; omega
          | 1, _, h => cases h; omega
          | 2, _, h => cases h; omega
          | 3, _, h => cases h; omega
          | 4, _, h => cases h; omega
          | 5, _, h => cases h; omega
          | 6, _, h => cases h; omega
          | 7, _, h => cases h; omega
          | 8, _, h => cases h; omega
          | 9, _, h => cases h; omega
        obtain ⟨_, hbtvr⟩ := eval_buildCtorFromRow_btvr (P := P) (cert := cert) (plan := plan)
          (d := w.outDataId) (ci := ci) (idx := idx) (c := cNode)
          (env := ("_frow", fieldRowVal [tag, f1, f2, f3]) :: env)
          agree kernel hptr hd
          (hck ▸ hdc) hpc hentry hflen hftLen hEnum harmCtor (by simp; omega) hrowLt
          (fun j sh ft v hsh hft hv => checkRowFitsDataFields_spec hRowFit hsh hft hv)
          rfl (by simpa using evBody)
        refine ⟨encodeFirSysNode L.cNodes [tag, f1, f2, f3], ?_, hcnt, ?_⟩
        · rw [hopEq] at hrow ⊢
          have hrow' : tbl.nodes[n]? = some [tag, f1, f2, f3] := hrow
          simp only [FixedKeyCtorLayout.opElems, List.getElem?_map, hrow', Option.map_some]
        · have hEncEq : encodeFirSysNode L.cNodes [tag, f1, f2, f3] =
              .ctor cNode ((([tag, f1, f2, f3].drop 1).take arm.fieldTypes.length).map fun v => .lit (.nat v)) := by
            simp [encodeFirSysNode, har, harmLen, List.getD, hcn]
          rw [hEncEq, hretEq]
          exact hbtvr

/-- **Single-witness soundness**: a checked `FixedIxvmWit` discharges the guarded hook clause for
`w.binding.funId` whenever `guard.allowed` supplies `vFkBox = encodeFirFixedKeyBox L tbl`. -/
theorem checkFixedIxvmWit_sound {world : World GLF} {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {L : FixedKeyCtorLayout} {tbl : FlatFixedTables} {fns : List Fn}
    {w : FixedIxvmWit}
    (agree : Agree world W (· ∈ byteNames))
    (kernel : KernelPrimContracts world)
    (fc : FixedIxvmContracts world tbl)
    (wfDec : w.binding.idxIsLimbs = true →
      Gadgets.WorldHasFn world GoldilocksLimbMul.glDecodePrimName ["p"]
        GuardedGlMul.expectedGlDecodePrimBody)
    (hHasFns : InlineFuseProof.WorldHasFns world fns)
    (hWit : checkFixedIxvmWit P cert plan L tbl fns w = true)
    {fd : Fun} (hfun : P.fun? w.binding.funId = some fd)
    {vs : List Val} {ws : List (SourceValue GLF)} {h h' : Heap GLF} {r : SourceValue GLF}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) w.binding.funId fd) vs ws)
    (ev : EvalFn world (qualified (funName w.binding.funId)) ws h r h')
    (hAllow : FkArgsAllowed P cert L.dFk (encodeFirFixedKeyBox L tbl) w.binding.funId vs) :
    ∃ (k : Nat) (v : Val),
      k ≤ w.binding.op.rowCount tbl + 1 ∧
      IxCC.Fir.evalCall P k w.binding.funId vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) w.binding.funId) v r := by
  unfold checkFixedIxvmWit at hWit
  simp only [hfun, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hWit
  obtain ⟨⟨⟨⟨hFnName, hAccLook⟩, hRet⟩, hParams⟩, hFn⟩ := hWit
  cases hp : fd.params with
  | nil => simp [hp] at hParams
  | cons p0 r0 =>
  cases r0 with
  | nil => simp [hp] at hParams
  | cons p1 r1 =>
  cases r1 with
  | cons _ _ => simp [hp] at hParams
  | nil =>
    rcases p0 with ⟨pFk, _⟩
    rcases p1 with ⟨pIdx, _⟩
    simp only [hp, Bool.and_eq_true] at hParams
    obtain ⟨hFkVar, hIdxRep⟩ := hParams
    cases hfind : fns.find? (·.name == w.binding.fnName) with
    | none => simp [hfind] at hFn
    | some fnDef =>
      simp only [hfind] at hFn
      cases hfp : fnDef.params with
      | nil => simp [hfp] at hFn
      | cons fp0 fr0 =>
      cases fr0 with
      | nil => simp [hfp] at hFn
      | cons fp1 fr1 =>
      cases fr1 with
      | cons _ _ => simp [hfp] at hFn
      | nil =>
        rcases fp0 with ⟨fkVar, _⟩
        rcases fp1 with ⟨idxVar, _⟩
        simp only [hfp, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hFn
        obtain ⟨⟨⟨⟨⟨hneFkIdx, hneFv⟩, hneFrow⟩, hneOk⟩, hneIdx⟩, hBodyEq⟩ := hFn
        have hfnMem : fnDef ∈ fns := List.mem_of_find?_eq_some hfind
        have hfnNm : fnDef.name = funName w.binding.funId := by
          have h1 := List.find?_some hfind
          exact (beq_iff_eq.mp h1).trans hFnName
        have hwf : Gadgets.WorldHasFn world (qualified (funName w.binding.funId))
            [fkVar, idxVar] (qualifyExprF GLF (fixedIxvmOpBody w.binding idxVar)) := by
          have hw := hHasFns fnDef hfnMem
          rw [hfnNm, hfp, hBodyEq] at hw
          simpa using hw
        have hplain : Lower.isPlainExpr (qualifyExprF GLF (fixedIxvmOpBody w.binding idxVar)) = true := by
          rw [Lower.isPlainExpr_qualifyExprF]
          exact FixedIxvmLink.isPlainExpr_fixedIxvmOpBody w.binding idxVar
        have hPreps : paramBigReps cert plan (bigFast P cert) w.binding.funId fd =
            [BigNatWholeProof.varBigRep cert plan (bigFast P cert) w.binding.funId pFk,
             BigNatWholeProof.varBigRep cert plan (bigFast P cert) w.binding.funId pIdx] := by
          unfold paramBigReps
          rw [hp]
          rfl
        rw [hPreps] at hbtvrs
        cases hbtvrs with
        | cons hbtvr0 rest0 =>
          cases rest0 with
          | cons hbtvr1 rest1 =>
            cases rest1
            rename_i vFk wFk vIdx wIdx
            have hvFkEq : vFk = encodeFirFixedKeyBox L tbl := by
              have h0 := hAllow fd hfun 0 pFk (by simp [hp]) hFkVar
              simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
              exact h0
            subst hvFkEq
            obtain ⟨_, evBody⟩ := Gadgets.evalFn_plain_inv hwf hplain ev
            simp only [List.zip_cons_cons, List.zip_nil_right] at evBody
            have hIdxLookup : ([(fkVar, wFk), (idxVar, wIdx)] : Environment GLF Nat).find?
                (·.1 == idxVar) = some (idxVar, wIdx) := by
              have hne : (fkVar == idxVar) = false := beq_false_of_ne hneFkIdx
              simp [hne]
            have hCore : ∃ (n : Nat) (vOut : Val),
                vIdx = .lit (.nat n) ∧
                (L.opElems tbl w.binding.op)[n]? = some vOut ∧
                n < w.binding.op.rowCount tbl ∧
                BTVR P cert plan (bigFast P cert) h'
                  (retBigRep cert plan (bigFast P cert) w.binding.funId) vOut r := by
              cases hlimb : w.binding.idxIsLimbs with
              | false =>
                simp only [hlimb, Bool.false_eq_true, ↓reduceIte] at hIdxRep
                simp only [fixedIxvmOpBody, hlimb, Bool.false_eq_true, ↓reduceIte] at evBody
                obtain ⟨n, _, hnatLim, rfl, rfl⟩ := BigNatWholeProof.BTVR.fieldNat_inv hIdxRep hbtvr1
                have hnLt : n < FieldLower.goldilocksModulus :=
                  lt_trans hnatLim (by decide : natLimit < FieldLower.goldilocksModulus)
                obtain ⟨vOut, hElem, hcnt, hbtvrOut⟩ :=
                  eval_fixedIxvmOpCore_sound agree kernel fc hRet ⟨hneFv, hneFrow⟩
                    hIdxLookup hnLt evBody
                exact ⟨n, vOut, rfl, hElem, hcnt, hbtvrOut⟩
              | true =>
                simp only [hlimb, ↓reduceIte, beq_iff_eq] at hIdxRep
                simp only [fixedIxvmOpBody, hlimb, ↓reduceIte] at evBody
                rw [hIdxRep] at hbtvr1
                obtain ⟨n, rfl, hRepLimbs⟩ := BTVR_bigNat_inv hbtvr1
                obtain ⟨hm, _, hnLt, evCore⟩ :=
                  eval_wrapLimbIndex agree (wfDec hlimb) hIdxLookup hRepLimbs evBody
                obtain ⟨vOut, hElem, hcnt, hbtvrOut⟩ :=
                  eval_fixedIxvmOpCore_sound agree kernel fc hRet
                    ⟨by decide, by decide⟩ (by simp) hnLt evCore
                exact ⟨n, vOut, rfl, hElem, hcnt, hbtvrOut⟩
            obtain ⟨n, vOut, rfl, hElem, hcnt, hbtvrOut⟩ := hCore
            refine ⟨n + 2, vOut, by omega, ?_, hbtvrOut⟩
            unfold encodeFirFixedKeyBox
            rcases hAccLook with ⟨hAcc, hLook⟩ | ⟨hAcc, hLook⟩
            · cases L.boxHasRest
              · exact checkFkAccessorFir_sound hAcc hLook (restFks := [])
                  (encodeFirFixedKeyDataFields_op L tbl w.binding.op) hElem
              · exact checkFkAccessorFir_sound hAcc hLook (restFks := [.ctor L.cFkNil []])
                  (encodeFirFixedKeyDataFields_op L tbl w.binding.op) hElem
            · cases L.boxHasRest
              · exact checkFkAccessorFir_sound hAcc hLook (restFks := [])
                  (encodeFirFixedKeyDataFields_op L tbl w.binding.op) hElem
              · exact checkFkAccessorFir_sound hAcc hLook (restFks := [.ctor L.cFkNil []])
                  (encodeFirFixedKeyDataFields_op L tbl w.binding.op) hElem

/-- **Combined `GuardedBoundHookCap`** for `oB = none`: merges any list of `fixed_ixvm.*`
witnesses (`fixedKeyCallGuard`) with arbitrary unrestricted `BigBoundSoundRelative` chip bindings
(such as guarded Goldilocks limb ops and BLAKE3 compress/MMCS bindings). -/
theorem fixedIxvm_guardedBoundHookCap {world : World GLF} {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {L : FixedKeyCtorLayout} {tbl : FlatFixedTables} {fns : List Fn}
    {otherBindings : List (FunId × String)} {fixedWits : List FixedIxvmWit}
    {bindSlope bindSlack maxDepth : Nat}
    (hProgFk : checkProgramFk P cert L.dFk = true)
    (agree : Agree world W (· ∈ byteNames))
    (kernel : KernelPrimContracts world)
    (fc : FixedIxvmContracts world tbl)
    (wfDec : fixedWits.any (·.binding.idxIsLimbs) = true →
      Gadgets.WorldHasFn world GoldilocksLimbMul.glDecodePrimName ["p"]
        GuardedGlMul.expectedGlDecodePrimBody)
    (hHasFns : InlineFuseProof.WorldHasFns world fns)
    (hFixed : fixedWits.all (checkFixedIxvmWit P cert plan L tbl fns) = true)
    (hOther : ∀ g chip, (g, chip) ∈ otherBindings →
      BigNatChainBridge.BigBoundSoundRelative P cert plan world g chip bindSlope bindSlack) :
    BigNatWholeProof.GuardedBoundHookCap P cert plan world
      (otherBindings.map Prod.fst ++ fixedWits.map (·.binding.funId))
      none maxDepth (fixedKeyCallGuard (encodeFirFixedKeyBox L tbl) hProgFk) := by
  intro f hf fd hfun hsz d' _ vs ws h r h' hbtvrs hvsOk evN hAllow
  rcases List.mem_append.mp hf with hInOther | hInFixed
  · obtain ⟨⟨g, chip⟩, hmem, rfl⟩ := List.mem_map.mp hInOther
    obtain ⟨firSpec, hSpec, hFir, hBridge⟩ := hOther g chip hmem
    obtain ⟨v, hfv, hbtvr⟩ := hSpec fd hfun d' vs ws h r h' hbtvrs hvsOk (hBridge d' ws h r h' evN)
    obtain ⟨k, _, hrun⟩ := hFir d' vs v hfv
    exact ⟨k, v, trivial, (IxCC.Fir.run_eq P k g vs).symm.trans hrun, hbtvr⟩
  · obtain ⟨w, hwMem, rfl⟩ := List.mem_map.mp hInFixed
    have hwOk := List.all_eq_true.mp hFixed w hwMem
    have hwfW : w.binding.idxIsLimbs = true →
        Gadgets.WorldHasFn world GoldilocksLimbMul.glDecodePrimName ["p"]
          GuardedGlMul.expectedGlDecodePrimBody :=
      fun hlimb => wfDec (List.any_eq_true.mpr ⟨w, hwMem, hlimb⟩)
    obtain ⟨k, v, _, hcall, hbtvr⟩ := checkFixedIxvmWit_sound agree kernel fc hwfW hHasFns hwOk
      hfun hbtvrs evN.toEvalFn hAllow
    exact ⟨k, v, trivial, hcall, hbtvr⟩

/-! ## Section 6: Opaque `FixedKeyBox` Heap Relocation (`evalFn_replace_opaque_ptr`) -/

/-- Address relocation shifting heap addresses `≥ midLen` upward by `Δ` while fixing `< midLen`. -/
def shiftGe (midLen Δ a : Nat) : Nat :=
  if a < midLen then a else a + Δ

private theorem shiftGe_lt {midLen Δ a : Nat} (h : a < midLen) : shiftGe midLen Δ a = a := by
  simp [shiftGe, h]

private theorem shiftGe_ge {midLen Δ a : Nat} (h : midLen ≤ a) : shiftGe midLen Δ a = a + Δ := by
  have hnot : ¬ a < midLen := Nat.not_lt.mpr h
  simp [shiftGe, hnot]

private theorem value_mapAddress_eq_self {f : Nat → Nat} :
    ∀ {h : Heap GLF} {b : Nat} {v : SourceValue GLF},
      HeapOrdered.HeapOrdered h b v →
      (∀ a, a < b → f a = a) →
      v.mapAddress f = v
  | _, _, .field _, _, _ => by simp [Aiur.Value.mapAddress]
  | h, b, .ptr t a, ho, hf => by
    unfold HeapOrdered.HeapOrdered at ho
    obtain ⟨hlt, _, _, _⟩ := ho
    simp [Aiur.Value.mapAddress, hf a hlt]
  | h, b, .tuple vs, ho, hf => by
    unfold HeapOrdered.HeapOrdered at ho
    simp only [Aiur.Value.mapAddress, Value.tuple.injEq]
    have hrec : ∀ (xs : List (SourceValue GLF)),
        (∀ u ∈ xs, sizeOf u < sizeOf (Value.tuple vs : SourceValue GLF)) →
        (∀ u ∈ xs, HeapOrdered.HeapOrdered h b u) →
        xs.map (Value.mapAddress f) = xs := by
      intro xs hsz hxs
      induction xs with
      | nil => rfl
      | cons u us ih =>
        have hlt := hsz u List.mem_cons_self
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨value_mapAddress_eq_self (hxs u List.mem_cons_self) hf,
          ih (fun w hw => hsz w (List.mem_cons_of_mem _ hw))
             (fun w hw => hxs w (List.mem_cons_of_mem _ hw))⟩
    exact hrec vs (fun u hu => by have := List.sizeOf_lt_of_mem hu; simp [Value.tuple.sizeOf_spec]; omega) ho
  | h, b, .construct nm ct vs, ho, hf => by
    unfold HeapOrdered.HeapOrdered at ho
    simp only [Aiur.Value.mapAddress, Value.construct.injEq, true_and]
    have hrec : ∀ (xs : List (SourceValue GLF)),
        (∀ u ∈ xs, sizeOf u < sizeOf (Value.construct nm ct vs : SourceValue GLF)) →
        (∀ u ∈ xs, HeapOrdered.HeapOrdered h b u) →
        xs.map (Value.mapAddress f) = xs := by
      intro xs hsz hxs
      induction xs with
      | nil => rfl
      | cons u us ih =>
        have hlt := hsz u List.mem_cons_self
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨value_mapAddress_eq_self (hxs u List.mem_cons_self) hf,
          ih (fun w hw => hsz w (List.mem_cons_of_mem _ hw))
             (fun w hw => hxs w (List.mem_cons_of_mem _ hw))⟩
    exact hrec vs (fun u hu => by have := List.sizeOf_lt_of_mem hu; simp [Value.construct.sizeOf_spec]; omega) ho
termination_by _ _ v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals simp_all [Value.tuple.sizeOf_spec, Value.construct.sizeOf_spec]

private theorem mapAddress_shiftGe_of_heapOrdered_le {h : Heap GLF} {b midLen Δ : Nat}
    {v : SourceValue GLF} (ho : HeapOrdered.HeapOrdered h b v) (hle : b ≤ midLen) :
    v.mapAddress (shiftGe midLen Δ) = v :=
  value_mapAddress_eq_self ho fun _ ha => shiftGe_lt (Nat.lt_of_lt_of_le ha hle)

private theorem constant_toValue_heapOrdered (h : Heap GLF) (b : Nat) :
    ∀ c : Aiur.Constant GLF, HeapOrdered.HeapOrdered h b (c.toValue : SourceValue GLF)
  | .field _ => by simp [Aiur.Constant.toValue, Aiur.Value.mapAddress, HeapOrdered.HeapOrdered]
  | .ptr _ a => Empty.elim a
  | .tuple cs => by
    unfold Aiur.Constant.toValue Aiur.Value.mapAddress HeapOrdered.HeapOrdered
    intro u hu
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
    exact constant_toValue_heapOrdered h b c
  | .construct _ _ cs => by
    unfold Aiur.Constant.toValue Aiur.Value.mapAddress HeapOrdered.HeapOrdered
    intro u hu
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
    exact constant_toValue_heapOrdered h b c

private theorem constant_toValue_mapAddress (f : Nat → Nat) (c : Aiur.Constant GLF) :
    (c.toValue : SourceValue GLF).mapAddress f = c.toValue := by
  simp [Aiur.Constant.toValue_mapAddress]

/-- Heap relation between an evaluation starting at `mid` (`h1`) and an evaluation starting at
`mid ++ boxCells` (`h2`), where `midLen = mid.length` and `Δ = boxCells.length`. -/
structure HeapShiftRel (midLen Δ : Nat) (h1 h2 : Heap GLF) : Prop where
  le_len : midLen ≤ h1.length
  len_eq : h2.length = h1.length + Δ
  prefix_eq : ∀ a, a < midLen → h2[a]? = h1[a]?
  suffix_eq : ∀ a, midLen ≤ a → a < h1.length →
    h2[a + Δ]? = (h1[a]?).map (Value.mapAddress (shiftGe midLen Δ))

private theorem HeapShiftRel.init (mid boxCells : Heap GLF) :
    HeapShiftRel mid.length boxCells.length mid (mid ++ boxCells) where
  le_len := Nat.le_refl _
  len_eq := by simp
  prefix_eq a ha := by rw [List.getElem?_append_left ha]
  suffix_eq a hge hlt := by omega

private theorem HeapShiftRel.snoc {midLen Δ : Nat} {h1 h2 : Heap GLF}
    (hr : HeapShiftRel midLen Δ h1 h2) (v : SourceValue GLF) :
    HeapShiftRel midLen Δ (h1 ++ [v]) (h2 ++ [v.mapAddress (shiftGe midLen Δ)]) where
  le_len := by simp; have := hr.le_len; omega
  len_eq := by simp [hr.len_eq]; omega
  prefix_eq a ha := by
    have ha1 : a < h1.length := Nat.lt_of_lt_of_le ha hr.le_len
    have ha2 : a < h2.length := by rw [hr.len_eq]; omega
    rw [List.getElem?_append_left ha2, List.getElem?_append_left ha1]
    exact hr.prefix_eq a ha
  suffix_eq a hge hlt := by
    simp only [List.length_append, List.length_singleton] at hlt
    by_cases ha : a < h1.length
    · have ha2 : a + Δ < h2.length := by rw [hr.len_eq]; omega
      rw [List.getElem?_append_left ha2, List.getElem?_append_left ha]
      exact hr.suffix_eq a hge ha
    · have haEq : a = h1.length := by omega
      subst haEq
      have hlen2 : h1.length + Δ = h2.length := hr.len_eq.symm
      rw [hlen2, List.getElem?_append_right (Nat.le_refl _),
        List.getElem?_append_right (Nat.le_refl _)]
      simp

private theorem HeapShiftRel.getElem?_of_heapOrdered {midLen Δ : Nat} {h1 h2 : Heap GLF}
    (hr : HeapShiftRel midLen Δ h1 h2) {t : Aiur.Ty} {a : Nat} {w : SourceValue GLF}
    (ho : HeapOrdered.HeapOrdered h1 h1.length (.ptr t a))
    (hget : h1[a]? = some w) :
    h2[shiftGe midLen Δ a]? = some (w.mapAddress (shiftGe midLen Δ)) ∧
    HeapOrdered.HeapOrdered h1 h1.length w := by
  unfold HeapOrdered.HeapOrdered at ho
  obtain ⟨hlt, w', hw', how'⟩ := ho
  rw [hget, Option.some.injEq] at hw'
  subst hw'
  refine ⟨?_, how'.le w (Nat.le_of_lt hlt)⟩
  by_cases ha : a < midLen
  · rw [shiftGe_lt ha, hr.prefix_eq a ha, hget,
      mapAddress_shiftGe_of_heapOrdered_le how' (Nat.le_of_lt ha)]
  · have hge : midLen ≤ a := Nat.not_lt.mp ha
    rw [shiftGe_ge hge, hr.suffix_eq a hge hlt, hget]
    rfl

private theorem HeapShiftRel.load {midLen Δ : Nat} {h1 h2 : Heap GLF}
    (hr : HeapShiftRel midLen Δ h1 h2) {v w : SourceValue GLF}
    (ho : HeapOrdered.HeapOrdered h1 h1.length v)
    (hload : Aiur.loadValue h1 v = .ok w) :
    Aiur.loadValue h2 (v.mapAddress (shiftGe midLen Δ)) = .ok (w.mapAddress (shiftGe midLen Δ)) ∧
    HeapOrdered.HeapOrdered h1 h1.length w := by
  cases v with
  | field _ | tuple _ | construct _ _ _ => simp [Aiur.loadValue] at hload
  | ptr t a =>
    simp only [Aiur.loadValue, Value.mapAddress] at hload ⊢
    cases hget : h1[a]? with
    | none => simp [hget] at hload
    | some cell =>
      simp only [hget] at hload
      by_cases hty : cell.type = t
      · simp only [hty, ne_eq, not_true_eq_false, ↓reduceIte, pure, Except.pure, bind,
          Except.bind, Except.ok.injEq] at hload
        subst hload
        obtain ⟨hget2, ho2⟩ := hr.getElem?_of_heapOrdered ho hget
        rw [hget2]
        simp [Aiur.Value.type_mapAddress, hty, ho2]
      · simp [hty] at hload

private theorem HeapShiftRel.heapValueEq {midLen Δ : Nat} {h1 h2 : Heap GLF}
    (hr : HeapShiftRel midLen Δ h1 h2) {x y : SourceValue GLF}
    (hox : HeapOrdered.HeapOrdered h1 h1.length x)
    (hoy : HeapOrdered.HeapOrdered h1 h1.length y)
    (heq : Aiur.HeapValueEq h1 x y) :
    Aiur.HeapValueEq h2 (x.mapAddress (shiftGe midLen Δ)) (y.mapAddress (shiftGe midLen Δ)) := by
  have hRec : ∀ {x y : SourceValue GLF}, Aiur.HeapValueEq h1 x y →
      HeapOrdered.HeapOrdered h1 h1.length x →
      HeapOrdered.HeapOrdered h1 h1.length y →
      Aiur.HeapValueEq h2 (x.mapAddress (shiftGe midLen Δ)) (y.mapAddress (shiftGe midLen Δ)) := by
    intro x y h
    induction h using Aiur.HeapValueEq.rec
      (motive_2 := fun xs ys _ =>
        (∀ u ∈ xs, HeapOrdered.HeapOrdered h1 h1.length u) →
        (∀ u ∈ ys, HeapOrdered.HeapOrdered h1 h1.length u) →
        List.Forall₂ (Aiur.HeapValueEq h2)
          (xs.map (Value.mapAddress (shiftGe midLen Δ)))
          (ys.map (Value.mapAddress (shiftGe midLen Δ)))) with
    | refl v => intro _ _; exact .refl _
    | tuple _ ih => intro hx hy; unfold HeapOrdered.HeapOrdered at hx hy; simp only [Value.mapAddress]; exact .tuple (ih hx hy)
    | construct _ ih => intro hx hy; unfold HeapOrdered.HeapOrdered at hx hy; simp only [Value.mapAddress]; exact .construct (ih hx hy)
    | ptr h1get h2get ht1 ht2 _ ih =>
      intro hx hy
      have hx' := hx; have hy' := hy
      unfold HeapOrdered.HeapOrdered at hx' hy'
      obtain ⟨ha1Lt, w1, hw1, how1⟩ := hx'
      obtain ⟨ha2Lt, w2, hw2, how2⟩ := hy'
      rw [h1get, Option.some.injEq] at hw1; subst hw1
      rw [h2get, Option.some.injEq] at hw2; subst hw2
      obtain ⟨h1get2, _⟩ := hr.getElem?_of_heapOrdered hx h1get
      obtain ⟨h2get2, _⟩ := hr.getElem?_of_heapOrdered hy h2get
      simp only [Value.mapAddress]
      exact .ptr h1get2 h2get2 (by rw [Aiur.Value.type_mapAddress, ht1])
        (by rw [Aiur.Value.type_mapAddress, ht2])
        (ih (how1.le _ (Nat.le_of_lt ha1Lt)) (how2.le _ (Nat.le_of_lt ha2Lt)))
    | nil => exact .nil
    | cons _ _ ihH ihT =>
      rename_i hx hy
      exact .cons (ihH (hx _ List.mem_cons_self) (hy _ List.mem_cons_self))
        (ihT (fun u hu => hx u (List.mem_cons_of_mem _ hu))
             (fun u hu => hy u (List.mem_cons_of_mem _ hu)))
  exact hRec heq hox hoy

private theorem projectValue_mapAddress {f : Nat → Nat} {v r : SourceValue GLF} {i : Nat}
    {h : Heap GLF} (ho : HeapOrdered.HeapOrdered h h.length v)
    (hp : Aiur.projectValue v i = .ok r) :
    Aiur.projectValue (v.mapAddress f) i = .ok (r.mapAddress f) ∧
    HeapOrdered.HeapOrdered h h.length r := by
  cases v with
  | field _ | ptr _ _ | construct _ _ _ => simp [Aiur.projectValue] at hp
  | tuple vs =>
    simp only [Aiur.projectValue, Value.mapAddress, List.getElem?_map] at hp ⊢
    cases hg : vs[i]? with
    | none => simp [hg] at hp
    | some u =>
      simp only [hg, Option.map_some, pure, Except.pure, Except.ok.injEq] at hp ⊢
      subst hp
      unfold HeapOrdered.HeapOrdered at ho
      exact ⟨rfl, ho u (List.mem_of_getElem? hg)⟩

private theorem sliceValue_mapAddress {f : Nat → Nat} {v r : SourceValue GLF}
    {start : Nat} {stop : Option Nat} {h : Heap GLF}
    (ho : HeapOrdered.HeapOrdered h h.length v)
    (hs : SourceSemantics.sliceValue v start stop = .ok r) :
    SourceSemantics.sliceValue (v.mapAddress f) start stop = .ok (r.mapAddress f) ∧
    HeapOrdered.HeapOrdered h h.length r := by
  cases v with
  | field _ | ptr _ _ | construct _ _ _ => simp [SourceSemantics.sliceValue] at hs
  | tuple vs =>
    simp only [SourceSemantics.sliceValue, Value.mapAddress, List.length_map] at hs ⊢
    by_cases hbad : (decide (start > stop.getD vs.length) || decide (stop.getD vs.length > vs.length)) = true
    · simp [hbad] at hs
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind,
        Except.ok.injEq] at hs ⊢
      subst r
      simp only [Value.mapAddress, Value.tuple.injEq, List.map_take, List.map_drop, true_and]
      unfold HeapOrdered.HeapOrdered at ho ⊢
      intro u hu
      exact ho u (List.mem_of_mem_drop (List.mem_of_mem_take hu))

private theorem memberValue_mapAddress {f : Nat → Nat} {types : SourceSemantics.Types}
    {field : Generic.FieldRef} {v r : SourceValue GLF} {h : Heap GLF}
    (ho : HeapOrdered.HeapOrdered h h.length v)
    (hm : SourceSemantics.memberValue types field v = .ok r) :
    SourceSemantics.memberValue types field (v.mapAddress f) = .ok (r.mapAddress f) ∧
    HeapOrdered.HeapOrdered h h.length r := by
  cases v with
  | field _ | ptr _ _ | tuple _ => simp [SourceSemantics.memberValue] at hm
  | construct nm ct vs =>
    simp only [SourceSemantics.memberValue, Value.mapAddress, List.length_map] at hm ⊢
    by_cases hbad : (nm != SourceSemantics.constructorName types (field.owner.getD (.named "$invalid" [])) ||
        ct != Generic.structConstructor || vs.length != field.arity) = true
    · simp [hbad, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hm
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind,
        List.getElem?_map] at hm ⊢
      cases hg : vs[field.index]? with
      | none => simp [hg] at hm
      | some u =>
        simp only [hg, Option.map_some, Except.ok.injEq] at hm ⊢
        subst r
        unfold HeapOrdered.HeapOrdered at ho
        exact ⟨rfl, ho u (List.mem_of_getElem? hg)⟩

private theorem evalNeg_mapAddress {f : Nat → Nat} {v r : SourceValue GLF} {h : Heap GLF}
    (hn : Aiur.evalNeg v = .ok r) :
    Aiur.evalNeg (v.mapAddress f) = .ok (r.mapAddress f) ∧
    HeapOrdered.HeapOrdered h h.length r := by
  cases v with
  | ptr _ _ | tuple _ | construct _ _ _ => simp [Aiur.evalNeg] at hn
  | field x =>
    simp only [Aiur.evalNeg, Except.ok.injEq] at hn
    subst r
    exact ⟨by simp [Aiur.evalNeg, Value.mapAddress], HeapOrdered.HeapOrdered.field _ _⟩

private theorem evalBinOp_mapAddress {f : Nat → Nat} {op : Aiur.BinOp} {x y r : SourceValue GLF}
    {h : Heap GLF} (hb : Aiur.evalBinOp op x y = .ok r) :
    Aiur.evalBinOp op (x.mapAddress f) (y.mapAddress f) = .ok (r.mapAddress f) ∧
    HeapOrdered.HeapOrdered h h.length r := by
  cases x with
  | ptr _ _ | tuple _ | construct _ _ _ => simp [Aiur.evalBinOp] at hb
  | field a =>
    cases y with
    | ptr _ _ | tuple _ | construct _ _ _ => simp [Aiur.evalBinOp] at hb
    | field b =>
      cases op <;> simp only [Aiur.evalBinOp, Value.mapAddress] at hb ⊢
      · simp only [Except.ok.injEq] at hb; subst r
        exact ⟨by simp [Value.mapAddress], HeapOrdered.HeapOrdered.field _ _⟩
      · simp only [Except.ok.injEq] at hb; subst r
        exact ⟨by simp [Value.mapAddress], HeapOrdered.HeapOrdered.field _ _⟩
      · simp only [Except.ok.injEq] at hb; subst r
        exact ⟨by simp [Value.mapAddress], HeapOrdered.HeapOrdered.field _ _⟩
      · by_cases hb0 : b = 0
        · simp [hb0] at hb
        · simp only [hb0, ↓reduceIte, Except.ok.injEq] at hb ⊢; subst r
          exact ⟨by simp [Value.mapAddress], HeapOrdered.HeapOrdered.field _ _⟩

private theorem update_replace_mapAddress {f : Nat → Nat} {types : Generic.Update.Types}
    {h : Heap GLF} :
    ∀ (path : Generic.UpdatePath) {base rep res : SourceValue GLF},
      HeapOrdered.HeapOrdered h h.length base →
      HeapOrdered.HeapOrdered h h.length rep →
      Generic.Update.replace types path base rep = some res →
      Generic.Update.replace types path (base.mapAddress f) (rep.mapAddress f) = some (res.mapAddress f) ∧
      HeapOrdered.HeapOrdered h h.length res
  | [], _, rep, res, _, horep, hEq => by
    simp only [Generic.Update.replace, Option.some.injEq] at hEq ⊢
    subst res
    exact ⟨rfl, horep⟩
  | step :: path, base, rep, res, hobase, horep, hEq => by
    simp only [Generic.Update.replace, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.pure_def, Option.some.injEq] at hEq
    obtain ⟨vals, hunp, vals', hmapM, hres⟩ := hEq
    subst res
    have hunp2 : Generic.Update.unpack types step (base.mapAddress f) =
        some (vals.map (Value.mapAddress f)) ∧
        (∀ u ∈ vals, HeapOrdered.HeapOrdered h h.length u) := by
      cases hown : step.owner <;> cases base <;>
        simp [Generic.Update.unpack, hown, Value.mapAddress] at hunp ⊢
      · obtain ⟨hlen, rfl⟩ := hunp
        unfold HeapOrdered.HeapOrdered at hobase
        exact ⟨⟨hlen, rfl⟩, hobase⟩
      · obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hunp
        unfold HeapOrdered.HeapOrdered at hobase
        exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩, hobase⟩
    have hmapM2 : ∀ (k : Nat) (xs ys : List (SourceValue GLF)),
        (∀ u ∈ xs, HeapOrdered.HeapOrdered h h.length u) →
        (xs.zipIdx k).mapM (fun (v, idx) =>
          if idx == step.position then Generic.Update.replace types path v rep else some v) = some ys →
        ((xs.map (Value.mapAddress f)).zipIdx k).mapM (fun (v, idx) =>
          if idx == step.position then Generic.Update.replace types path v (rep.mapAddress f) else some v) =
          some (ys.map (Value.mapAddress f)) ∧
        (∀ u ∈ ys, HeapOrdered.HeapOrdered h h.length u) := by
      intro k xs
      induction xs generalizing k with
      | nil =>
        intro ys _ hm
        simp only [List.zipIdx_nil, List.mapM_nil, pure, Option.pure_def, Option.some.injEq] at hm
        subst hm
        exact ⟨rfl, fun _ h => by cases h⟩
      | cons x xs ih =>
        intro ys hxs hm
        simp only [List.zipIdx_cons, List.map_cons, List.mapM_cons, bind, Option.bind_eq_bind,
          Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq] at hm ⊢
        obtain ⟨y, hy, ytl, hytl, rfl⟩ := hm
        obtain ⟨htl2, hotl⟩ := ih (k + 1) ytl (fun u hu => hxs u (List.mem_cons_of_mem _ hu)) hytl
        by_cases hpos : (k == step.position) = true
        · simp only [hpos, ↓reduceIte] at hy ⊢
          obtain ⟨hy2, hoy⟩ := update_replace_mapAddress path (hxs x List.mem_cons_self) horep hy
          refine ⟨⟨y.mapAddress f, hy2, ytl.map (Value.mapAddress f), htl2, rfl⟩, ?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hoy
          · exact hotl u hu'
        · simp only [hpos, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hy ⊢
          rcases hy with rfl
          refine ⟨⟨x.mapAddress f, rfl, ytl.map (Value.mapAddress f), htl2, rfl⟩, ?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hxs _ List.mem_cons_self
          · exact hotl u hu'
    obtain ⟨hm2, hoVals'⟩ := hmapM2 0 vals vals' hunp2.2 hmapM
    have hpack : (Generic.Update.pack types step vals').mapAddress f =
        Generic.Update.pack types step (vals'.map (Value.mapAddress f)) ∧
        HeapOrdered.HeapOrdered h h.length (Generic.Update.pack types step vals') := by
      cases hown : step.owner
      · exact ⟨by simp [hown, Generic.Update.pack, Value.mapAddress],
          by simp only [hown, Generic.Update.pack]; unfold HeapOrdered.HeapOrdered; exact hoVals'⟩
      · exact ⟨by simp [hown, Generic.Update.pack, Value.mapAddress],
          by simp only [hown, Generic.Update.pack]; unfold HeapOrdered.HeapOrdered; exact hoVals'⟩
    refine ⟨?_, hpack.2⟩
    simp only [Generic.Update.replace, bind, Option.bind_eq_bind, hunp2.1, Option.bind_some,
      hm2, pure, Option.pure_def, hpack.1]

private theorem update_value_mapAddress {f : Nat → Nat} {types : Generic.Update.Types}
    {paths : List Generic.UpdatePath} {vs : List (SourceValue GLF)} {res : SourceValue GLF}
    {h : Heap GLF}
    (hovs : ∀ u ∈ vs, HeapOrdered.HeapOrdered h h.length u)
    (hu : Generic.Update.value types paths vs = .ok res) :
    Generic.Update.value types paths (vs.map (Value.mapAddress f)) = .ok (res.mapAddress f) ∧
    HeapOrdered.HeapOrdered h h.length res := by
  cases vs with
  | nil => simp [Generic.Update.value] at hu
  | cons base reps =>
    simp only [Generic.Update.value, List.map_cons] at hu ⊢
    cases ha : Generic.Update.apply types paths base reps with
    | none => simp [ha] at hu
    | some r =>
      simp only [ha, Except.ok.injEq] at hu
      subst hu
      have happ : ∀ (ps : List Generic.UpdatePath) (b : SourceValue GLF) (rs : List (SourceValue GLF))
          (out : SourceValue GLF),
          HeapOrdered.HeapOrdered h h.length b →
          (∀ u ∈ rs, HeapOrdered.HeapOrdered h h.length u) →
          Generic.Update.apply types ps b rs = some out →
          Generic.Update.apply types ps (b.mapAddress f) (rs.map (Value.mapAddress f)) =
            some (out.mapAddress f) ∧ HeapOrdered.HeapOrdered h h.length out := by
        intro ps
        induction ps with
        | nil =>
          intro b rs out hb _ h0
          cases rs with
          | nil =>
            simp only [Generic.Update.apply, Option.some.injEq] at h0 ⊢
            subst h0
            exact ⟨rfl, hb⟩
          | cons _ _ => simp [Generic.Update.apply] at h0
        | cons p ps ih =>
          intro b rs out hb hrs h0
          cases rs with
          | nil => simp [Generic.Update.apply] at h0
          | cons rp rrest =>
            simp only [Generic.Update.apply, Option.bind_eq_bind, Option.bind_eq_some_iff] at h0
            obtain ⟨b1, hrep1, hrest1⟩ := h0
            obtain ⟨hrep2, hob1⟩ :=
              update_replace_mapAddress p hb (hrs rp List.mem_cons_self) hrep1
            obtain ⟨hrest2, hoout⟩ :=
              ih b1 rrest out hob1 (fun u hu => hrs u (List.mem_cons_of_mem _ hu)) hrest1
            unfold Generic.Update.apply
            simp only [List.map_cons, bind, Option.bind]
            rw [hrep2]
            exact ⟨hrest2, hoout⟩
      obtain ⟨h2, ho2⟩ := happ paths base reps r (hovs base List.mem_cons_self)
        (fun u hu => hovs u (List.mem_cons_of_mem _ hu)) ha
      exact ⟨by simp [h2], ho2⟩

private theorem value_mapAddress_of_pointerFree {f : Nat → Nat} :
    ∀ (v : SourceValue GLF), v.pointerFree = true → v.mapAddress f = v
  | .field _, _ => by simp [Aiur.Value.mapAddress]
  | .ptr _ _, h => by simp [Aiur.Value.pointerFree] at h
  | .tuple vs, h => by
    simp only [Aiur.Value.pointerFree, List.all_eq_true] at h
    simp only [Aiur.Value.mapAddress, Value.tuple.injEq]
    have hrec : ∀ (xs : List (SourceValue GLF)),
        (∀ u ∈ xs, sizeOf u < sizeOf (Value.tuple vs : SourceValue GLF)) →
        (∀ u ∈ xs, u.pointerFree = true) →
        xs.map (Value.mapAddress f) = xs := by
      intro xs hsz hpf
      induction xs with
      | nil => rfl
      | cons u us ih =>
        have hlt := hsz u List.mem_cons_self
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨value_mapAddress_of_pointerFree u (hpf u List.mem_cons_self),
          ih (fun w hw => hsz w (List.mem_cons_of_mem _ hw))
             (fun w hw => hpf w (List.mem_cons_of_mem _ hw))⟩
    exact hrec vs (fun u hu => by have := List.sizeOf_lt_of_mem hu; simp [Value.tuple.sizeOf_spec]; omega)
      (fun u hu => h _ (List.mem_map_of_mem hu))
  | .construct nm ct vs, h => by
    simp only [Aiur.Value.pointerFree, List.all_eq_true] at h
    simp only [Aiur.Value.mapAddress, Value.construct.injEq, true_and]
    have hrec : ∀ (xs : List (SourceValue GLF)),
        (∀ u ∈ xs, sizeOf u < sizeOf (Value.construct nm ct vs : SourceValue GLF)) →
        (∀ u ∈ xs, u.pointerFree = true) →
        xs.map (Value.mapAddress f) = xs := by
      intro xs hsz hpf
      induction xs with
      | nil => rfl
      | cons u us ih =>
        have hlt := hsz u List.mem_cons_self
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨value_mapAddress_of_pointerFree u (hpf u List.mem_cons_self),
          ih (fun w hw => hsz w (List.mem_cons_of_mem _ hw))
             (fun w hw => hpf w (List.mem_cons_of_mem _ hw))⟩
    exact hrec vs (fun u hu => by have := List.sizeOf_lt_of_mem hu; simp [Value.construct.sizeOf_spec]; omega)
      (fun u hu => h _ (List.mem_map_of_mem hu))
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals simp_all [Value.tuple.sizeOf_spec, Value.construct.sizeOf_spec]

private theorem builtin_eval_mapAddress {midLen Δ : Nat} {h1 h2 : Heap GLF}
    (hr : HeapShiftRel midLen Δ h1 h2) {op : Generic.Builtin}
    {vs : List (SourceValue GLF)} {res : SourceValue GLF}
    (hovs : ∀ u ∈ vs, HeapOrdered.HeapOrdered h1 h1.length u)
    (happ : Generic.Builtin.eval h1 op vs res) :
    Generic.Builtin.eval h2 op (vs.map (Value.mapAddress (shiftGe midLen Δ)))
      (res.mapAddress (shiftGe midLen Δ)) ∧
    HeapOrdered.HeapOrdered h1 h1.length res := by
  cases op with
  | ascribe t =>
    cases vs with
    | nil => simp [Generic.Builtin.eval, Generic.Builtin.apply] at happ
    | cons v rest =>
      cases rest with
      | cons _ _ => simp [Generic.Builtin.eval, Generic.Builtin.apply] at happ
      | nil =>
        simp only [Generic.Builtin.eval, Generic.Builtin.apply, Except.ok.injEq] at happ ⊢
        subst happ
        exact ⟨rfl, hovs v List.mem_cons_self⟩
  | debug l =>
    simp only [Generic.Builtin.eval, Generic.Builtin.apply, Except.ok.injEq] at happ ⊢
    subst res
    exact ⟨by simp [Value.mapAddress], by unfold HeapOrdered.HeapOrdered; intro _ h; cases h⟩
  | assertEq a =>
    cases vs with
    | nil => simp [Generic.Builtin.eval, Generic.Builtin.apply] at happ
    | cons v1 r1 =>
      cases r1 with
      | nil => simp [Generic.Builtin.eval, Generic.Builtin.apply] at happ
      | cons v2 r2 =>
        cases r2 with
        | cons _ _ => simp [Generic.Builtin.eval, Generic.Builtin.apply] at happ
        | nil =>
          simp only [Generic.Builtin.eval, Generic.Builtin.apply, Aiur.evalAssertEq,
            Bool.and_eq_true] at happ ⊢
          by_cases hpf : v1.pointerFree = true ∧ v2.pointerFree = true
          · simp only [hpf, and_self, ↓reduceIte] at happ
            by_cases heq : v1 = v2
            · subst heq
              simp only [↓reduceIte, Except.ok.injEq] at happ
              subst res
              simp only [List.map_cons, List.map_nil, value_mapAddress_of_pointerFree v1 hpf.1,
                hpf.1, and_self, ↓reduceIte, Value.mapAddress, true_and]
              unfold HeapOrdered.HeapOrdered
              intro _ h; cases h
            · simp [heq] at happ
          · simp [hpf] at happ
  | ptrEq =>
    cases vs with
    | nil => simp [Generic.Builtin.eval, Generic.Builtin.ptrEqEval] at happ
    | cons v1 r1 =>
      cases r1 with
      | nil => simp [Generic.Builtin.eval, Generic.Builtin.ptrEqEval] at happ
      | cons v2 r2 =>
        cases r2 with
        | cons _ _ => simp [Generic.Builtin.eval, Generic.Builtin.ptrEqEval] at happ
        | nil =>
          cases v1 <;> cases v2 <;> simp only [Generic.Builtin.eval, Generic.Builtin.ptrEqEval] at happ
          rename_i t1 a1 t2 a2
          obtain ⟨rfl, ha1, ha2, eqb, rfl, heqb⟩ := happ
          have ha1' : shiftGe midLen Δ a1 < h2.length := by
            rw [hr.len_eq]; unfold shiftGe; split <;> omega
          have ha2' : shiftGe midLen Δ a2 < h2.length := by
            rw [hr.len_eq]; unfold shiftGe; split <;> omega
          refine ⟨?_, HeapOrdered.HeapOrdered.field _ _⟩
          simp only [Generic.Builtin.eval, Generic.Builtin.ptrEqEval, List.map_cons, List.map_nil,
            Value.mapAddress, true_and]
          refine ⟨ha1', ha2', eqb, by cases eqb <;> rfl, fun htr => ?_⟩
          have h1eq := hr.heapValueEq (hovs _ List.mem_cons_self)
            (hovs _ (List.mem_cons_of_mem _ List.mem_cons_self)) (heqb htr)
          simpa [Value.mapAddress] using h1eq

private theorem reorderBindings_mapAddress {f : Nat → Nat} {bs : Environment GLF Nat}
    {h : Heap GLF} (hobs : ∀ p ∈ bs, HeapOrdered.HeapOrdered h h.length p.2) :
    ∀ (names : List String) (positions : List Nat) (ord : Environment GLF Nat),
      Generic.reorderBindings names positions bs = some ord →
      Generic.reorderBindings names positions (bs.map fun p => (p.1, p.2.mapAddress f)) =
        some (ord.map fun p => (p.1, p.2.mapAddress f)) ∧
      (∀ p ∈ ord, HeapOrdered.HeapOrdered h h.length p.2)
  | [], [], ord, hr => by
    simp only [Generic.reorderBindings, Option.some.injEq] at hr ⊢
    subst ord
    exact ⟨rfl, fun _ h => by cases h⟩
  | _ :: _, [], _, hr | [], _ :: _, _, hr => by simp [Generic.reorderBindings] at hr
  | nm :: names, idx :: positions, ord, hr => by
    simp only [Generic.reorderBindings, bind, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.pure_def, Option.some.injEq, List.getElem?_map] at hr ⊢
    obtain ⟨b, hb, rest, hrest, rfl⟩ := hr
    obtain ⟨hrest2, horest⟩ := reorderBindings_mapAddress hobs names positions rest hrest
    refine ⟨⟨(b.1, b.2.mapAddress f), by simp [hb],
        rest.map fun p => (p.1, p.2.mapAddress f), hrest2, rfl⟩, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hobs b (List.mem_of_getElem? hb)
    · exact horest p hp'

private theorem matchListWith_mapAddress {A : Type} {f : Nat → Nat} {h : Heap GLF}
    {m1 m2 : A → SourceValue GLF → Except EvalError (Option (Environment GLF Nat))} :
    ∀ (ps : List A) (vs : List (SourceValue GLF)) (opt : Option (Environment GLF Nat)),
      (∀ a ∈ ps, ∀ v ∈ vs, HeapOrdered.HeapOrdered h h.length v →
        ∀ o, m1 a v = .ok o →
          m2 a (v.mapAddress f) = .ok (o.map fun bs => bs.map fun p => (p.1, p.2.mapAddress f)) ∧
          (∀ bs, o = some bs → ∀ p ∈ bs, HeapOrdered.HeapOrdered h h.length p.2)) →
      (∀ v ∈ vs, HeapOrdered.HeapOrdered h h.length v) →
      SourceSemantics.matchListWith m1 ps vs = .ok opt →
      SourceSemantics.matchListWith m2 ps (vs.map (Value.mapAddress f)) =
        .ok (opt.map fun bs => bs.map fun p => (p.1, p.2.mapAddress f)) ∧
      (∀ bs, opt = some bs → ∀ p ∈ bs, HeapOrdered.HeapOrdered h h.length p.2)
  | [], [], opt, _, _, hm => by
    simp only [SourceSemantics.matchListWith, List.map_nil, pure, Except.pure,
      Except.ok.injEq] at hm ⊢
    subst hm
    exact ⟨rfl, fun bs hbs p hp => by cases hbs; cases hp⟩
  | _ :: _, [], opt, _, _, hm | [], _ :: _, opt, _, _, hm => by
    simp only [SourceSemantics.matchListWith, List.map_nil, List.map_cons, pure, Except.pure,
      Except.ok.injEq] at hm ⊢
    subst hm
    exact ⟨rfl, fun _ h => by cases h⟩
  | p :: ps, v :: vs, opt, hstep, hovs, hm => by
    simp only [SourceSemantics.matchListWith, List.map_cons, bind, Except.bind] at hm ⊢
    cases h1 : m1 p v with
    | error e => simp [h1] at hm
    | ok o1 =>
      rw [h1] at hm
      obtain ⟨h2, ho1⟩ := hstep p List.mem_cons_self v List.mem_cons_self
        (hovs v List.mem_cons_self) o1 h1
      rw [h2]
      cases o1 with
      | none =>
        simp only [Option.map_none, pure, Except.pure, Except.ok.injEq] at hm ⊢
        subst hm
        exact ⟨rfl, fun _ h => by cases h⟩
      | some bs1 =>
        simp only [Option.map_some] at hm ⊢
        cases hrest : SourceSemantics.matchListWith m1 ps vs with
        | error e => simp [hrest] at hm
        | ok o2 =>
          rw [hrest] at hm
          obtain ⟨hrest2, ho2⟩ := matchListWith_mapAddress ps vs o2
            (fun a ha u hu => hstep a (List.mem_cons_of_mem _ ha) u (List.mem_cons_of_mem _ hu))
            (fun u hu => hovs u (List.mem_cons_of_mem _ hu)) hrest
          rw [hrest2]
          cases o2 with
          | none =>
            simp only [Option.map_none, pure, Except.pure, Except.ok.injEq] at hm ⊢
            subst hm
            exact ⟨rfl, fun _ h => by cases h⟩
          | some bs2 =>
            simp only [Option.map_some, pure, Except.pure, Except.ok.injEq] at hm ⊢
            subst hm
            refine ⟨by simp [List.map_append], fun bs hbs q hq => ?_⟩
            cases hbs
            rcases List.mem_append.mp hq with hq1 | hq2
            · exact ho1 bs1 rfl q hq1
            · exact ho2 bs2 rfl q hq2

private theorem matchPatternWith_mapAddress {midLen Δ : Nat} {h1 h2 : Heap GLF}
    (hr : HeapShiftRel midLen Δ h1 h2)
    (constant : String → Generic.Ty → Except EvalError (Generic.Pattern GLF)) :
    ∀ (depth : Nat) (types : SourceSemantics.Types) (pat : Generic.Pattern GLF)
      (v : SourceValue GLF) (opt : Option (Environment GLF Nat)),
      HeapOrdered.HeapOrdered h1 h1.length v →
      SourceSemantics.matchPatternWith constant depth types h1 pat v = .ok opt →
      SourceSemantics.matchPatternWith constant depth types h2 pat
        (v.mapAddress (shiftGe midLen Δ)) =
        .ok (opt.map fun bs => bs.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ))) ∧
      (∀ bs, opt = some bs → ∀ p ∈ bs, HeapOrdered.HeapOrdered h1 h1.length p.2)
  | depth, types, .literal x, v, opt, _, hm => by
    cases v with
    | field y =>
      simp only [SourceSemantics.matchPatternWith, Aiur.Pattern.bindings, Value.mapAddress,
        pure, Except.pure, Except.ok.injEq] at hm ⊢
      subst hm
      by_cases hxy : x = y <;> simp [hxy]
    | ptr _ _ | tuple _ | construct _ _ _ =>
      simp only [SourceSemantics.matchPatternWith, Aiur.Pattern.bindings, Value.mapAddress,
        pure, Except.pure, Except.ok.injEq] at hm ⊢
      subst hm
      exact ⟨rfl, fun _ h => by cases h⟩
  | depth, types, .wildcard, v, opt, _, hm => by
    simp only [SourceSemantics.matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
    subst hm
    exact ⟨rfl, fun bs hbs p hp => by cases hbs; cases hp⟩
  | depth, types, .bind nm, v, opt, hov, hm => by
    simp only [SourceSemantics.matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
    subst hm
    exact ⟨rfl, fun bs hbs p hp => by
      cases hbs
      simp only [List.mem_singleton] at hp
      subst hp
      exact hov⟩
  | depth, types, .global nm ann, v, opt, hov, hm => by
    cases ann with
    | none => simp [SourceSemantics.matchPatternWith] at hm
    | some ty =>
      cases depth with
      | zero => simp [SourceSemantics.matchPatternWith] at hm
      | succ d' =>
        simp only [SourceSemantics.matchPatternWith, bind, Except.bind] at hm ⊢
        cases hc : constant nm (ty.subst types) with
        | error e => simp [hc] at hm
        | ok body =>
          rw [hc] at hm
          exact matchPatternWith_mapAddress hr constant d' [] body v opt hov hm
  | depth, types, .load pat, v, opt, hov, hm => by
    simp only [SourceSemantics.matchPatternWith, bind, Except.bind] at hm ⊢
    cases hl : Aiur.loadValue h1 v with
    | error e => simp [hl] at hm
    | ok w =>
      rw [hl] at hm
      obtain ⟨hl2, how⟩ := hr.load hov hl
      rw [hl2]
      exact matchPatternWith_mapAddress hr constant depth types pat w opt how hm
  | depth, types, .orElse left right layout, v, opt, hov, hm => by
    simp only [SourceSemantics.matchPatternWith, bind, Except.bind] at hm ⊢
    cases hL : SourceSemantics.matchPatternWith constant depth types h1 left v with
    | error e => simp [hL] at hm
    | ok oL =>
      rw [hL] at hm
      obtain ⟨hL2, hoL⟩ := matchPatternWith_mapAddress hr constant depth types left v oL hov hL
      rw [hL2]
      cases oL with
      | some bsL =>
        simp only [Option.map_some, pure, Except.pure] at hm ⊢
        cases hord : Generic.reorderBindings layout.names (List.range layout.names.length) bsL with
        | none => simp [hord] at hm
        | some ord =>
          simp only [hord, Except.ok.injEq] at hm
          subst opt
          obtain ⟨hord2, hoord⟩ := reorderBindings_mapAddress (f := shiftGe midLen Δ) (hoL bsL rfl) layout.names _ ord hord
          exact ⟨by simp [hord2], fun _ h p hp => by cases h; exact hoord p hp⟩
      | none =>
        simp only [Option.map_none] at hm ⊢
        cases hR : SourceSemantics.matchPatternWith constant depth types h1 right v with
        | error e => simp [hR, Functor.map, Except.map] at hm
        | ok oR =>
          rw [hR] at hm
          obtain ⟨hR2, hoR⟩ := matchPatternWith_mapAddress hr constant depth types right v oR hov hR
          rw [hR2]
          cases oR with
          | none =>
            simp only [Option.map_none, Functor.map, Except.map, pure, Except.pure,
              Except.ok.injEq] at hm ⊢
            subst opt
            exact ⟨rfl, fun _ h => by cases h⟩
          | some bsR =>
            simp only [Option.map_some, Functor.map, Except.map, pure, Except.pure] at hm ⊢
            cases hord : Generic.reorderBindings layout.names layout.rightOrder bsR with
            | none => simp [hord] at hm
            | some ord =>
              simp only [hord, Except.ok.injEq] at hm
              subst opt
              obtain ⟨hord2, hoord⟩ := reorderBindings_mapAddress (f := shiftGe midLen Δ) (hoR bsR rfl) layout.names _ ord hord
              exact ⟨by simp [hord2], fun _ h p hp => by cases h; exact hoord p hp⟩
  | depth, types, .tuple ps, v, opt, hov, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, pure, Except.pure,
        Except.ok.injEq] at hm ⊢
      subst opt
      exact ⟨rfl, fun _ h => by cases h⟩
    | tuple vs =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, List.length_map] at hm ⊢
      by_cases hlen : (ps.length != vs.length) = true
      · simp only [hlen, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm ⊢
        subst opt
        exact ⟨rfl, fun _ h => by cases h⟩
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hm ⊢
        have hstep : ∀ (a : {x // x ∈ ps}), a ∈ ps.attach → ∀ u ∈ vs,
            HeapOrdered.HeapOrdered h1 h1.length u → ∀ o,
            SourceSemantics.matchPatternWith constant depth types h1 a.val u = .ok o →
            SourceSemantics.matchPatternWith constant depth types h2 a.val
              (u.mapAddress (shiftGe midLen Δ)) =
              .ok (o.map fun bs => bs.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ))) ∧
            (∀ bs, o = some bs → ∀ p ∈ bs, HeapOrdered.HeapOrdered h1 h1.length p.2) := by
          intro a _ u _ hou o ho
          have hsz := List.sizeOf_lt_of_mem a.property
          exact matchPatternWith_mapAddress hr constant depth types a.val u o hou ho
        unfold HeapOrdered.HeapOrdered at hov
        exact matchListWith_mapAddress ps.attach vs opt hstep hov hm
  | depth, types, .array ps, v, opt, hov, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, pure, Except.pure,
        Except.ok.injEq] at hm ⊢
      subst opt
      exact ⟨rfl, fun _ h => by cases h⟩
    | tuple vs =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, List.length_map] at hm ⊢
      by_cases hlen : (ps.length != vs.length) = true
      · simp only [hlen, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm ⊢
        subst opt
        exact ⟨rfl, fun _ h => by cases h⟩
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hm ⊢
        have hstep : ∀ (a : {x // x ∈ ps}), a ∈ ps.attach → ∀ u ∈ vs,
            HeapOrdered.HeapOrdered h1 h1.length u → ∀ o,
            SourceSemantics.matchPatternWith constant depth types h1 a.val u = .ok o →
            SourceSemantics.matchPatternWith constant depth types h2 a.val
              (u.mapAddress (shiftGe midLen Δ)) =
              .ok (o.map fun bs => bs.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ))) ∧
            (∀ bs, o = some bs → ∀ p ∈ bs, HeapOrdered.HeapOrdered h1 h1.length p.2) := by
          intro a _ u _ hou o ho
          have hsz := List.sizeOf_lt_of_mem a.property
          exact matchPatternWith_mapAddress hr constant depth types a.val u o hou ho
        unfold HeapOrdered.HeapOrdered at hov
        exact matchListWith_mapAddress ps.attach vs opt hstep hov hm
  | depth, types, .repeat pat n, v, opt, hov, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, pure, Except.pure,
        Except.ok.injEq] at hm ⊢
      subst opt
      exact ⟨rfl, fun _ h => by cases h⟩
    | tuple vs =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, List.length_map] at hm ⊢
      by_cases hlen : (vs.length != n) = true
      · simp only [hlen, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm ⊢
        subst opt
        exact ⟨rfl, fun _ h => by cases h⟩
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hm ⊢
        have hstep : ∀ (_ : Unit), () ∈ List.replicate n () → ∀ u ∈ vs,
            HeapOrdered.HeapOrdered h1 h1.length u → ∀ o,
            SourceSemantics.matchPatternWith constant depth types h1 pat u = .ok o →
            SourceSemantics.matchPatternWith constant depth types h2 pat
              (u.mapAddress (shiftGe midLen Δ)) =
              .ok (o.map fun bs => bs.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ))) ∧
            (∀ bs, o = some bs → ∀ p ∈ bs, HeapOrdered.HeapOrdered h1 h1.length p.2) :=
          fun _ _ u _ hou o ho => matchPatternWith_mapAddress hr constant depth types pat u o hou ho
        unfold HeapOrdered.HeapOrdered at hov
        exact matchListWith_mapAddress (List.replicate n ()) vs opt hstep hov hm
  | depth, types, .record head ps, v, opt, hov, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, pure, Except.pure,
        Except.ok.injEq] at hm ⊢
      subst opt
      exact ⟨rfl, fun _ h => by cases h⟩
    | construct nm ct vs =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, List.length_map] at hm ⊢
      by_cases h1c : (nm != SourceSemantics.constructorName types head.type ||
          ct != Generic.structConstructor) = true
      · simp only [h1c, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm ⊢
        subst opt
        exact ⟨rfl, fun _ h => by cases h⟩
      · simp only [h1c, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hm ⊢
        let ordered := head.order (ps.attach.map some) none
        by_cases h2c : (ordered.length != vs.length) = true
        · simp only [ordered, h2c, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm ⊢
          subst opt
          exact ⟨rfl, fun _ h => by cases h⟩
        · simp only [ordered, h2c, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hm ⊢
          unfold HeapOrdered.HeapOrdered at hov
          exact matchListWith_mapAddress (head.order (ps.attach.map some) none) vs opt
            (fun child _ u _ hou o ho => by
              cases child with
              | none =>
                simp only [Except.ok.injEq] at ho ⊢
                subst o
                exact ⟨rfl, fun bs hbs p hp => by cases hbs; cases hp⟩
              | some pat =>
                have hsz := List.sizeOf_lt_of_mem pat.property
                exact matchPatternWith_mapAddress hr constant depth types pat.val u o hou ho)
            hov hm
  | depth, types, .construct t c ps, v, opt, hov, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, pure, Except.pure,
        Except.ok.injEq] at hm ⊢
      subst opt
      exact ⟨rfl, fun _ h => by cases h⟩
    | construct nm ct vs =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, List.length_map] at hm ⊢
      by_cases hcond : (nm != SourceSemantics.constructorName types t || ct != c ||
          ps.length != vs.length) = true
      · simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm ⊢
        subst opt
        exact ⟨rfl, fun _ h => by cases h⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hm ⊢
        have hstep : ∀ (a : {x // x ∈ ps}), a ∈ ps.attach → ∀ u ∈ vs,
            HeapOrdered.HeapOrdered h1 h1.length u → ∀ o,
            SourceSemantics.matchPatternWith constant depth types h1 a.val u = .ok o →
            SourceSemantics.matchPatternWith constant depth types h2 a.val
              (u.mapAddress (shiftGe midLen Δ)) =
              .ok (o.map fun bs => bs.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ))) ∧
            (∀ bs, o = some bs → ∀ p ∈ bs, HeapOrdered.HeapOrdered h1 h1.length p.2) := by
          intro a _ u _ hou o ho
          have hsz := List.sizeOf_lt_of_mem a.property
          exact matchPatternWith_mapAddress hr constant depth types a.val u o hou ho
        unfold HeapOrdered.HeapOrdered at hov
        exact matchListWith_mapAddress ps.attach vs opt hstep hov hm
  | depth, types, .constructAs ps' t c ps, v, opt, hov, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, pure, Except.pure,
        Except.ok.injEq] at hm ⊢
      subst opt
      exact ⟨rfl, fun _ h => by cases h⟩
    | construct nm ct vs =>
      simp only [SourceSemantics.matchPatternWith, Value.mapAddress, List.length_map] at hm ⊢
      by_cases hcond : (nm != SourceSemantics.constructorName types t || ct != c ||
          ps.length != vs.length) = true
      · simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm ⊢
        subst opt
        exact ⟨rfl, fun _ h => by cases h⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hm ⊢
        have hstep : ∀ (a : {x // x ∈ ps}), a ∈ ps.attach → ∀ u ∈ vs,
            HeapOrdered.HeapOrdered h1 h1.length u → ∀ o,
            SourceSemantics.matchPatternWith constant depth types h1 a.val u = .ok o →
            SourceSemantics.matchPatternWith constant depth types h2 a.val
              (u.mapAddress (shiftGe midLen Δ)) =
              .ok (o.map fun bs => bs.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ))) ∧
            (∀ bs, o = some bs → ∀ p ∈ bs, HeapOrdered.HeapOrdered h1 h1.length p.2) := by
          intro a _ u _ hou o ho
          have hsz := List.sizeOf_lt_of_mem a.property
          exact matchPatternWith_mapAddress hr constant depth types a.val u o hou ho
        unfold HeapOrdered.HeapOrdered at hov
        exact matchListWith_mapAddress ps.attach vs opt hstep hov hm
termination_by depth _ pat _ _ => (depth, sizeOf pat)
decreasing_by
  all_goals simp_wf
  all_goals omega

private theorem selectArm_mapAddress {midLen Δ : Nat} {world : World GLF} {h1 h2 : Heap GLF}
    (hr : HeapShiftRel midLen Δ h1 h2) {types : SourceSemantics.Types}
    {v : SourceValue GLF} {arms : List (Generic.Pattern GLF × Generic.Expr GLF)}
    {bs : Environment GLF Nat} {body : Generic.Expr GLF}
    (hov : HeapOrdered.HeapOrdered h1 h1.length v)
    (hsel : SourceSemantics.selectArm world types h1 v arms = .ok (some (bs, body))) :
    SourceSemantics.selectArm world types h2 (v.mapAddress (shiftGe midLen Δ)) arms =
      .ok (some (bs.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ)), body)) ∧
    (∀ p ∈ bs, HeapOrdered.HeapOrdered h1 h1.length p.2) := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm] at hsel
  | cons arm rest ih =>
    rcases arm with ⟨pat, armBody⟩
    simp only [SourceSemantics.selectArm, bind, Except.bind] at hsel ⊢
    cases hm : world.matchPattern types h1 pat v with
    | error e => simp [hm] at hsel
    | ok opt =>
      rw [hm] at hsel
      obtain ⟨hm2, ho⟩ := matchPatternWith_mapAddress hr world.constant world.constDepth types
        pat v opt hov hm
      change world.matchPattern types h2 pat (v.mapAddress (shiftGe midLen Δ)) = _ at hm2
      rw [hm2]
      cases opt with
      | some bs' =>
        simp only [Option.map_some, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
          Prod.mk.injEq] at hsel ⊢
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨⟨rfl, rfl⟩, ho bs' rfl⟩
      | none =>
        simp only [Option.map_none] at hsel ⊢
        exact ih hsel

/-- A world whose `prepare` is equivariant under arbitrary address maps `Value.mapAddress f`
and binds only argument values into `locals`. -/
def WorldMapAddrOk (w : World GLF) : Prop :=
  ∀ (f : Nat → Nat) (nm : String) (args : List (SourceValue GLF))
    (types : SourceSemantics.Types) (locals : Environment GLF Nat) (body : Generic.Expr GLF),
    w.prepare nm args = .ok (types, locals, body) →
    (∀ p ∈ locals, p.2 ∈ args) ∧
    w.prepare nm (args.map (Value.mapAddress f)) =
      .ok (types, locals.map (fun p => (p.1, p.2.mapAddress f)), body)

private theorem zip_map_right_eq {α β γ : Type} (g : β → γ) :
    ∀ (xs : List α) (ys : List β),
      xs.zip (ys.map g) = (xs.zip ys).map (fun p => (p.1, g p.2))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => by simp [zip_map_right_eq g xs ys]

private theorem generic_wellFormed_mapAddress (enums : String → Option Aiur.EnumDecl)
    (f : Nat → Nat) : ∀ (v : SourceValue GLF),
    Generic.wellFormed enums (v.mapAddress f) = Generic.wellFormed enums v
  | .field _ | .ptr _ _ => by simp [Value.mapAddress, Generic.wellFormed]
  | .tuple xs => by
    simp only [Value.mapAddress, Generic.wellFormed, List.map_map, Function.comp_def]
    have hrec : ∀ (ys : List (SourceValue GLF)),
        (∀ u ∈ ys, sizeOf u < sizeOf (Value.tuple xs : SourceValue GLF)) →
        ys.map (fun u => Generic.wellFormed enums (u.mapAddress f)) =
          ys.map (Generic.wellFormed enums) := by
      intro ys hsz
      induction ys with
      | nil => rfl
      | cons u us ih =>
        have hlt := hsz u List.mem_cons_self
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨generic_wellFormed_mapAddress enums f u,
          ih (fun w hw => hsz w (List.mem_cons_of_mem _ hw))⟩
    rw [hrec xs (fun u hu => by have := List.sizeOf_lt_of_mem hu; simp [Value.tuple.sizeOf_spec]; omega)]
  | .construct n c xs => by
    simp only [Value.mapAddress, Generic.wellFormed, List.map_map, Function.comp_def,
      Aiur.Value.type_mapAddress]
    have hrec : ∀ (ys : List (SourceValue GLF)),
        (∀ u ∈ ys, sizeOf u < sizeOf (Value.construct n c xs : SourceValue GLF)) →
        ys.map (fun u => Generic.wellFormed enums (u.mapAddress f)) =
          ys.map (Generic.wellFormed enums) := by
      intro ys hsz
      induction ys with
      | nil => rfl
      | cons u us ih =>
        have hlt := hsz u List.mem_cons_self
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨generic_wellFormed_mapAddress enums f u,
          ih (fun w hw => hsz w (List.mem_cons_of_mem _ hw))⟩
    rw [hrec xs (fun u hu => by have := List.sizeOf_lt_of_mem hu; simp [Value.construct.sizeOf_spec]; omega)]
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals simp_all [Value.tuple.sizeOf_spec, Value.construct.sizeOf_spec]

theorem worldMapAddrOk_source (s : Generic.Source GLF) : WorldMapAddrOk s.world := by
  intro f nm args types locals body hp
  simp only [Generic.Source.world, Generic.sourceWorld] at hp ⊢
  cases hfn : s.program.sourceFunction? nm with
  | some sf =>
    simp only [hfn] at hp ⊢
    simp only [Generic.SourceFunction.prepare, List.map_map, Function.comp_def,
      Aiur.Value.type_mapAddress, generic_wellFormed_mapAddress] at hp ⊢
    split at hp
    · next hcond =>
      simp only [hcond, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      simp only [hcond, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq]
      exact ⟨fun p hp => (List.of_mem_zip hp).2, by simp [zip_map_right_eq]⟩
    · simp at hp
  | none =>
    simp only [hfn, bind, Except.bind, pure, Except.pure] at hp ⊢
    rw [Aiur.lookupMap_mapAddress]
    cases hlk : Aiur.lookupMap s.tables nm args with
    | error e => simp [hlk] at hp
    | ok c =>
      simp only [hlk, Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      exact ⟨(fun _ h => by cases h), rfl⟩

theorem worldMapAddrOk_unfusedWorldExcept (skip : List String) (s : Generic.Source GLF)
    (fns : List Fn) :
    WorldMapAddrOk (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) := by
  intro f nm args types locals body hp
  unfold InlineFuseDriverBridge.unfusedWorldExcept InlineFuseProof.overlayWorld at hp ⊢
  dsimp only at hp ⊢
  cases hfind : fns.find? (fun g => qualified g.name == nm) with
  | some g =>
    simp only [hfind, List.length_map] at hp ⊢
    split at hp
    · next hlen =>
      simp only [hlen, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      simp only [hlen, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq]
      exact ⟨fun p hp => (List.of_mem_zip hp).2, by simp [zip_map_right_eq]⟩
    · simp at hp
  | none =>
    simp only [hfind] at hp ⊢
    unfold InlineFuseDriverBridge.stripProgAndSkipWorld at hp ⊢
    dsimp only at hp ⊢
    cases hof : (Generic.Instance.ofSymbol nm).toOption with
    | none => exact worldMapAddrOk_source s f nm args types locals body (by simpa [hof] using hp)
    | some inst =>
      simp only [hof] at hp ⊢
      by_cases hskip : (InlineFuseProof.isProgQName inst.name || skip.contains inst.name) = true
      · simp only [Bool.or_eq_true, List.contains_iff_mem] at hskip
        simp [hskip] at hp
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        exact worldMapAddrOk_source s f nm args types locals body hp

private theorem find?_map_val {f : Nat → Nat} {locals : Environment GLF Nat} {nm : String}
    {v : SourceValue GLF} (h : locals.find? (·.1 == nm) = some (nm, v)) :
    (locals.map fun p => (p.1, p.2.mapAddress f)).find? (·.1 == nm) = some (nm, v.mapAddress f) := by
  induction locals with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.find?_cons, List.map_cons] at h ⊢
    cases heq : (hd.1 == nm) with
    | true =>
      simp only [heq, Option.some.injEq] at h ⊢
      subst h
      rfl
    | false =>
      simp only [heq] at h ⊢
      exact ih h

private theorem heapOrdered_extends {h1 h1' : Heap GLF} {v : SourceValue GLF}
    (ext : Heap.Extends h1 h1') (ho : HeapOrdered.HeapOrdered h1 h1.length v) :
    HeapOrdered.HeapOrdered h1' h1'.length v :=
  (ho.mono (Heap.Extends.iff_isPrefix.mp ext) h1.length v).le v ext.length_le

private theorem recordHead_order_mapAddress {f : Nat → Nat} (head : Generic.RecordHead)
    (vs : List (SourceValue GLF)) (h : Heap GLF)
    (hovs : ∀ u ∈ vs, HeapOrdered.HeapOrdered h h.length u) :
    (head.order vs (.tuple [])).map (Value.mapAddress f) =
      head.order (vs.map (Value.mapAddress f)) (.tuple []) ∧
    ∀ u ∈ head.order vs (.tuple []), HeapOrdered.HeapOrdered h h.length u := by
  unfold Generic.RecordHead.order
  simp only [List.length_map, List.map_map]
  refine ⟨?_, ?_⟩
  · apply List.map_congr_left
    intro slot _
    simp only [Function.comp_def]
    cases slot with
    | none => simp [Value.mapAddress]
    | some idx =>
      simp only [Option.bind_some, List.getElem?_map]
      cases vs[idx]? <;> simp [Value.mapAddress]
  · intro u hu
    obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hu
    cases slot with
    | none =>
      simp only [Option.bind_none, Option.getD_none]
      unfold HeapOrdered.HeapOrdered
      intro _ hm; cases hm
    | some idx =>
      simp only [Option.bind_some]
      cases hg : vs[idx]? with
      | none =>
        simp only [Option.getD_none]
        unfold HeapOrdered.HeapOrdered
        intro _ hm; cases hm
      | some v =>
        simp only [Option.getD_some]
        exact hovs v (List.mem_of_getElem? hg)

/-- Pure address-shift equivariance for `EvalFn` in a `WorldMapAddrOk` world. -/
private theorem evalFn_shiftGe {world : World GLF} {midLen Δ : Nat} (hw : WorldMapAddrOk world)
    {nm : String} {args : List (SourceValue GLF)} {h1 h1' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalFn world nm args h1 r h1')
    {h2 : Heap GLF} (hr : HeapShiftRel midLen Δ h1 h2)
    (hoa : ∀ v ∈ args, HeapOrdered.HeapOrdered h1 h1.length v) :
    ∃ h2', HeapShiftRel midLen Δ h1' h2' ∧
      HeapOrdered.HeapOrdered h1' h1'.length r ∧
      EvalFn world nm (args.map (Value.mapAddress (shiftGe midLen Δ)))
        h2 (r.mapAddress (shiftGe midLen Δ)) h2' := by
  have hMain :
      ∀ {nm : String} {args : List (SourceValue GLF)} {h1 h1' : Heap GLF} {r : SourceValue GLF},
        EvalFn world nm args h1 r h1' →
        ∀ {h2 : Heap GLF}, HeapShiftRel midLen Δ h1 h2 →
          (∀ v ∈ args, HeapOrdered.HeapOrdered h1 h1.length v) →
          ∃ h2', HeapShiftRel midLen Δ h1' h2' ∧
            HeapOrdered.HeapOrdered h1' h1'.length r ∧
            EvalFn world nm (args.map (Value.mapAddress (shiftGe midLen Δ)))
              h2 (r.mapAddress (shiftGe midLen Δ)) h2' := by
    intro nm args h1 h1' r ev
    induction ev using SourceSemantics.EvalFn.rec
      (motive_1 := fun ts ls e b res a _ =>
        ∀ {h2 : Heap GLF}, HeapShiftRel midLen Δ b h2 →
          (∀ p ∈ ls, HeapOrdered.HeapOrdered b b.length p.2) →
          ∃ h2', HeapShiftRel midLen Δ a h2' ∧
            HeapOrdered.HeapOrdered a a.length res ∧
            EvalExpr world ts (ls.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ)))
              e h2 (res.mapAddress (shiftGe midLen Δ)) h2')
      (motive_2 := fun ts ls es b vs a _ =>
        ∀ {h2 : Heap GLF}, HeapShiftRel midLen Δ b h2 →
          (∀ p ∈ ls, HeapOrdered.HeapOrdered b b.length p.2) →
          ∃ h2', HeapShiftRel midLen Δ a h2' ∧
            (∀ v ∈ vs, HeapOrdered.HeapOrdered a a.length v) ∧
            EvalArgs world ts (ls.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ)))
              es h2 (vs.map (Value.mapAddress (shiftGe midLen Δ))) h2')
      (motive_4 := fun ts ls e b tgt res a _ =>
        ∀ {h2 : Heap GLF}, HeapShiftRel midLen Δ b h2 →
          (∀ p ∈ ls, HeapOrdered.HeapOrdered b b.length p.2) →
          ∃ h2', HeapShiftRel midLen Δ a h2' ∧
            HeapOrdered.HeapOrdered a a.length res ∧
            EvalExit world ts (ls.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ)))
              e h2 tgt (res.mapAddress (shiftGe midLen Δ)) h2')
      (motive_5 := fun ts ls es b tgt res a _ =>
        ∀ {h2 : Heap GLF}, HeapShiftRel midLen Δ b h2 →
          (∀ p ∈ ls, HeapOrdered.HeapOrdered b b.length p.2) →
          ∃ h2', HeapShiftRel midLen Δ a h2' ∧
            HeapOrdered.HeapOrdered a a.length res ∧
            EvalArgsExit world ts (ls.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ)))
              es h2 tgt (res.mapAddress (shiftGe midLen Δ)) h2') with
    | block _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', ev'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .block ev'⟩
    | blockExit _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', ev'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .blockExit ev'⟩
    | literal =>
      rename_i h2 hr _
      exact ⟨h2, hr, HeapOrdered.HeapOrdered.field _ _,
        by simpa [Value.mapAddress] using (SourceSemantics.EvalExpr.literal (world := world) (types := _) (locals := _) (heap := h2))⟩
    | var hlk =>
      rename_i h2 hr hol
      exact ⟨h2, hr, hol _ (List.mem_of_find?_eq_some hlk), .var (find?_map_val hlk)⟩
    | global hlk hint _ ih =>
      rename_i h2 hr _
      obtain ⟨h2', hr', hor', ev'⟩ := ih hr (fun _ h => by cases h)
      exact ⟨h2', hr', hor', .global hlk hint ev'⟩
    | tuple _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hovs', evA'⟩ := ih hr hol
      exact ⟨h2', hr', (by unfold HeapOrdered.HeapOrdered; exact hovs'),
        by simpa [Value.mapAddress] using SourceSemantics.EvalExpr.tuple evA'⟩
    | array _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hovs', evA'⟩ := ih hr hol
      exact ⟨h2', hr', (by unfold HeapOrdered.HeapOrdered; exact hovs'),
        by simpa [Value.mapAddress] using SourceSemantics.EvalExpr.array evA'⟩
    | «repeat» _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hov', evV'⟩ := ih hr hol
      refine ⟨h2', hr', ?_, ?_⟩
      · unfold HeapOrdered.HeapOrdered
        intro u hu; rw [List.eq_of_mem_replicate hu]; exact hov'
      · simpa [Value.mapAddress, List.map_replicate] using SourceSemantics.EvalExpr.«repeat» evV'
    | index _ hproj ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hov', evV'⟩ := ih hr hol
      obtain ⟨hproj', hor'⟩ := projectValue_mapAddress hov' hproj
      exact ⟨h2', hr', hor', .index evV' hproj'⟩
    | slice _ hsl ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hov', evV'⟩ := ih hr hol
      obtain ⟨hsl', hor'⟩ := sliceValue_mapAddress hov' hsl
      exact ⟨h2', hr', hor', .slice evV' hsl'⟩
    | builtin _ happ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hovs', evA'⟩ := ih hr hol
      obtain ⟨happ', hor'⟩ := builtin_eval_mapAddress hr' hovs' happ
      exact ⟨h2', hr', hor', .builtin evA' happ'⟩
    | update _ hupd ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hovs', evA'⟩ := ih hr hol
      obtain ⟨hupd', hor'⟩ := update_value_mapAddress hovs' hupd
      exact ⟨h2', hr', hor', .update evA' hupd'⟩
    | record _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hovs', evA'⟩ := ih hr hol
      obtain ⟨hordMap, hordHo⟩ := recordHead_order_mapAddress (f := shiftGe midLen Δ) _ _ _ hovs'
      refine ⟨h2', hr', by unfold HeapOrdered.HeapOrdered; exact hordHo, ?_⟩
      simp only [Value.mapAddress, hordMap]
      exact .record evA'
    | member _ hmem ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hov', evV'⟩ := ih hr hol
      obtain ⟨hmem', hor'⟩ := memberValue_mapAddress hov' hmem
      exact ⟨h2', hr', hor', .member evV' hmem'⟩
    | construct _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hovs', evA'⟩ := ih hr hol
      exact ⟨h2', hr', (by unfold HeapOrdered.HeapOrdered; exact hovs'),
        by simpa [Value.mapAddress] using SourceSemantics.EvalExpr.construct evA'⟩
    | constructAs _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hovs', evA'⟩ := ih hr hol
      exact ⟨h2', hr', (by unfold HeapOrdered.HeapOrdered; exact hovs'),
        by simpa [Value.mapAddress] using SourceSemantics.EvalExpr.constructAs evA'⟩
    | project _ hproj ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hov', evV'⟩ := ih hr hol
      obtain ⟨hproj', hor'⟩ := projectValue_mapAddress hov' hproj
      exact ⟨h2', hr', hor', .project evV' hproj'⟩
    | letValue evV hmat _ ih1 ih2 =>
      rename_i h2 hr hol
      obtain ⟨hm2, hrm, hov, evV'⟩ := ih1 hr hol
      obtain ⟨hmat2, hobs⟩ := matchPatternWith_mapAddress hrm world.constant world.constDepth
        _ _ _ (some _) hov hmat
      obtain ⟨h2', hr', hor', evB'⟩ := ih2 hrm (fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hobs _ rfl p hp1
        · exact heapOrdered_extends evV.heap_extends (hol p hp2))
      rw [List.map_append] at evB'
      exact ⟨h2', hr', hor', .letValue evV' hmat2 evB'⟩
    | store evV ih =>
      rename_i inputS middleS h2 hr hol
      obtain ⟨hm2, hrm, hov, evV'⟩ := ih hr hol
      have hshift : shiftGe midLen Δ middleS.length = hm2.length := by
        rw [shiftGe_ge hrm.le_len, hrm.len_eq]
      have hoPtr : HeapOrdered.HeapOrdered (middleS ++ [inputS]) (middleS ++ [inputS]).length
          (.ptr inputS.type middleS.length) :=
        HeapOrdered.HeapOrdered.ptr_snoc _ hov (by simp)
      refine ⟨hm2 ++ [inputS.mapAddress (shiftGe midLen Δ)], hrm.snoc _, hoPtr, ?_⟩
      simpa [Value.mapAddress, Aiur.Value.type_mapAddress, hshift] using SourceSemantics.EvalExpr.store evV'
    | load _ hld ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hop, evP'⟩ := ih hr hol
      obtain ⟨hld2, hor'⟩ := hr'.load hop hld
      exact ⟨h2', hr', hor', .load evP' hld2⟩
    | hint _ hty ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', _, evK'⟩ := ih hr hol
      refine ⟨h2', hr', constant_toValue_heapOrdered _ _ _, ?_⟩
      rw [constant_toValue_mapAddress]
      exact .hint evK' hty
    | neg _ hneg ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', _, evV'⟩ := ih hr hol
      obtain ⟨hneg2, hor'⟩ := evalNeg_mapAddress hneg
      exact ⟨h2', hr', hor', .neg evV' hneg2⟩
    | binary evL _ hop ih1 ih2 =>
      rename_i h2 hr hol
      obtain ⟨hm2, hrm, _, evL'⟩ := ih1 hr hol
      obtain ⟨h2', hr', _, evR'⟩ := ih2 hrm
        (fun p hp => heapOrdered_extends evL.heap_extends (hol p hp))
      obtain ⟨hop2, hor'⟩ := evalBinOp_mapAddress hop
      exact ⟨h2', hr', hor', .binary evL' evR' hop2⟩
    | call _ _ ih1 ih2 =>
      rename_i h2 hr hol
      obtain ⟨hm2, hrm, hovs, evA'⟩ := ih1 hr hol
      obtain ⟨h2', hr', hor', evC'⟩ := ih2 hrm hovs
      exact ⟨h2', hr', hor', .call evA' evC'⟩
    | matchValue evV hsel _ ih1 ih2 =>
      rename_i h2 hr hol
      obtain ⟨hm2, hrm, hov, evV'⟩ := ih1 hr hol
      obtain ⟨hsel2, hobs⟩ := selectArm_mapAddress hrm hov hsel
      obtain ⟨h2', hr', hor', evB'⟩ := ih2 hrm (fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hobs p hp1
        · exact heapOrdered_extends evV.heap_extends (hol p hp2))
      rw [List.map_append] at evB'
      exact ⟨h2', hr', hor', .matchValue evV' hsel2 evB'⟩
    | nil =>
      rename_i h2 hr _
      exact ⟨h2, hr, (fun _ h => by cases h), SourceSemantics.EvalArgs.nil⟩
    | cons evH evT ih1 ih2 =>
      rename_i h2 hr hol
      obtain ⟨hm2, hrm, hoh, evH'⟩ := ih1 hr hol
      obtain ⟨h2', hr', hot, evT'⟩ := ih2 hrm
        (fun p hp => heapOrdered_extends evH.heap_extends (hol p hp))
      refine ⟨h2', hr', fun u hu => ?_, .cons evH' evT'⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact heapOrdered_extends evT.heap_extends hoh
      · exact hot u hu'
    | intro hprep _ ih =>
      intro h2 hr hoa
      obtain ⟨hsub, hprep2⟩ := hw (shiftGe midLen Δ) _ _ _ _ _ hprep
      obtain ⟨h2', hr', hor', evB'⟩ := ih hr (fun p hp => hoa p.2 (hsub p hp))
      exact ⟨h2', hr', hor', .intro hprep2 evB'⟩
    | returned hprep _ ih =>
      intro h2 hr hoa
      obtain ⟨hsub, hprep2⟩ := hw (shiftGe midLen Δ) _ _ _ _ _ hprep
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr (fun p hp => hoa p.2 (hsub p hp))
      exact ⟨h2', hr', hor', .returned hprep2 evE'⟩
    | exit _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evV'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .exit evV'⟩
    | exitPayload _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .exitPayload evE'⟩
    | fromBlock hne _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromBlock hne evE'⟩
    | fromGlobal hlk hint _ ih =>
      rename_i h2 hr _
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr (fun _ h => by cases h)
      exact ⟨h2', hr', hor', .fromGlobal hlk hint evE'⟩
    | fromTuple _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evA'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromTuple evA'⟩
    | fromArray _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evA'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromArray evA'⟩
    | fromRepeat _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromRepeat evE'⟩
    | fromIndex _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromIndex evE'⟩
    | fromSlice _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromSlice evE'⟩
    | fromBuiltin _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evA'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromBuiltin evA'⟩
    | fromUpdate _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evA'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromUpdate evA'⟩
    | fromRecord _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evA'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromRecord evA'⟩
    | fromMember _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromMember evE'⟩
    | fromConstruct _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evA'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromConstruct evA'⟩
    | fromConstructAs _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evA'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromConstructAs evA'⟩
    | fromProject _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromProject evE'⟩
    | fromLetValue _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromLetValue evE'⟩
    | letBody evV hmat _ ih1 ih2 =>
      rename_i h2 hr hol
      obtain ⟨hm2, hrm, hov, evV'⟩ := ih1 hr hol
      obtain ⟨hmat2, hobs⟩ := matchPatternWith_mapAddress hrm world.constant world.constDepth
        _ _ _ (some _) hov hmat
      obtain ⟨h2', hr', hor', evE'⟩ := ih2 hrm (fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hobs _ rfl p hp1
        · exact heapOrdered_extends evV.heap_extends (hol p hp2))
      rw [List.map_append] at evE'
      exact ⟨h2', hr', hor', .letBody evV' hmat2 evE'⟩
    | fromStore _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromStore evE'⟩
    | fromLoad _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromLoad evE'⟩
    | fromHint _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromHint evE'⟩
    | fromNeg _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromNeg evE'⟩
    | binaryLeft _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .binaryLeft evE'⟩
    | binaryRight evL _ ih1 ih2 =>
      rename_i h2 hr hol
      obtain ⟨hm2, hrm, _, evL'⟩ := ih1 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih2 hrm
        (fun p hp => heapOrdered_extends evL.heap_extends (hol p hp))
      exact ⟨h2', hr', hor', .binaryRight evL' evE'⟩
    | fromCall _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evA'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromCall evA'⟩
    | fromMatchValue _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .fromMatchValue evE'⟩
    | matchBody evV hsel _ ih1 ih2 =>
      rename_i h2 hr hol
      obtain ⟨hm2, hrm, hov, evV'⟩ := ih1 hr hol
      obtain ⟨hsel2, hobs⟩ := selectArm_mapAddress hrm hov hsel
      obtain ⟨h2', hr', hor', evE'⟩ := ih2 hrm (fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hobs p hp1
        · exact heapOrdered_extends evV.heap_extends (hol p hp2))
      rw [List.map_append] at evE'
      exact ⟨h2', hr', hor', .matchBody evV' hsel2 evE'⟩
    | head _ ih =>
      rename_i h2 hr hol
      obtain ⟨h2', hr', hor', evE'⟩ := ih hr hol
      exact ⟨h2', hr', hor', .head evE'⟩
    | tail evH _ ih1 ih2 =>
      rename_i h2 hr hol
      obtain ⟨hm2, hrm, _, evH'⟩ := ih1 hr hol
      obtain ⟨h2', hr', hor', evT'⟩ := ih2 hrm
        (fun p hp => heapOrdered_extends evH.heap_extends (hol p hp))
      exact ⟨h2', hr', hor', .tail evH' evT'⟩
  exact hMain ev hr hoa

/-! ### Syntactic `FixedKeyBox` opacity check & opaque value replacement -/

/-- Parameter names of `f` whose lowered type equals `fkTy`. -/
def fkParamNames (fkTy : Lower.Ty) (f : Fn) : List String :=
  (f.params.filter fun p => p.2 == fkTy).map Prod.fst

/-- Parameter mask for `qNm`: empty if `qNm` is not in `fns` or has no `fkTy` parameter,
otherwise the boolean list marking each `fkTy` parameter position. -/
def fkMaskOf (fns : List Fn) (fkTy : Lower.Ty) (qNm : String) : List Bool :=
  match fns.find? (fun f => qualified f.name == qNm) with
  | none => []
  | some f =>
    if f.params.any (fun p => p.2 == fkTy) then
      f.params.map (fun p => p.2 == fkTy)
    else []

mutual
/-- Check that a plain pattern `pat` binds no variable in `fkNames` (and uses only plain
non-global, non-orElse, non-record, non-load patterns). -/
def patNoBindFk (fkNames : List String) : Lower.Pat → Bool
  | .literal _ | .wildcard => true
  | .bind x => !fkNames.contains x
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps =>
    patListNoBindFk fkNames ps
  | .repeat p _ => patNoBindFk fkNames p
  | _ => false

def patListNoBindFk (fkNames : List String) : List Lower.Pat → Bool
  | [] => true
  | p :: ps => patNoBindFk fkNames p && patListNoBindFk fkNames ps
end

private theorem matchListWith_noBindFk {A : Type} {fkNames : List String}
    {m : A → SourceValue GLF → Except EvalError (Option (Environment GLF Nat))} :
    ∀ (ps : List A) (vs : List (SourceValue GLF)) (bs : Environment GLF Nat),
      (∀ a ∈ ps, ∀ v bs', m a v = .ok (some bs') → ∀ p ∈ bs', p.1 ∉ fkNames) →
      SourceSemantics.matchListWith m ps vs = .ok (some bs) →
      ∀ p ∈ bs, p.1 ∉ fkNames
  | [], [], bs, _, hm => by
    simp only [SourceSemantics.matchListWith, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hm
    subst hm
    intro _ h; cases h
  | _ :: _, [], _, _, hm | [], _ :: _, _, _, hm => by
    simp [SourceSemantics.matchListWith] at hm
  | a :: ps, v :: vs, bs, hstep, hm => by
    simp only [SourceSemantics.matchListWith, bind, Except.bind] at hm
    cases h1 : m a v with
    | error e => simp [h1] at hm
    | ok o1 =>
      rw [h1] at hm
      cases o1 with
      | none => simp at hm
      | some bs1 =>
        simp only at hm
        cases h2 : SourceSemantics.matchListWith m ps vs with
        | error e => simp [h2] at hm
        | ok o2 =>
          rw [h2] at hm
          cases o2 with
          | none => simp at hm
          | some bs2 =>
            simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
            subst hm
            intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact hstep a List.mem_cons_self v bs1 h1 p hp1
            · exact matchListWith_noBindFk ps vs bs2
                (fun x hx => hstep x (List.mem_cons_of_mem _ hx)) h2 p hp2

private theorem patListNoBindFk_mem {fkNames : List String} :
    ∀ {ps : List Lower.Pat}, patListNoBindFk fkNames ps = true →
      ∀ q ∈ ps, patNoBindFk fkNames q = true
  | [], _, _, h => by cases h
  | q :: qs, hpl, r, hr => by
    simp only [patListNoBindFk, Bool.and_eq_true] at hpl
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hpl.1
    · exact patListNoBindFk_mem hpl.2 r hr'

private theorem patNoBindFk_sound {world : World GLF} {h : Heap GLF} {fkNames : List String} :
    ∀ (pat : Lower.Pat) (v : SourceValue GLF) (bs : Environment GLF Nat),
      patNoBindFk fkNames pat = true →
      world.matchPattern [] h (Generic.Pattern.map Nat.cast (Lower.qualifyPat pat)) v = .ok (some bs) →
      ∀ p ∈ bs, p.1 ∉ fkNames
  | .literal _, v, bs, _, hm => by
    cases v with
    | field y =>
      simp only [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map,
        Aiur.Pattern.bindings, pure, Except.pure, Except.ok.injEq] at hm
      split at hm
      · simp only [Option.some.injEq] at hm; subst hm; intro _ h; cases h
      · cases hm
    | ptr _ _ | tuple _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map,
        Aiur.Pattern.bindings] at hm
  | .wildcard, _, bs, _, hm => by
    simp only [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map,
      pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm
    intro _ h; cases h
  | .bind x, _, bs, hnb, hm => by
    simp only [patNoBindFk, Bool.not_eq_true'] at hnb
    simp only [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map,
      pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    intro hmem
    have hct : fkNames.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hnb
    cases hnb
  | .tuple ps, v, bs, hnb, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map] at hm
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map] at hm
      split at hm
      · simp at hm
      · have hAll := patListNoBindFk_mem hnb
        apply matchListWith_noBindFk _ vs bs _ hm
        intro a _ u bs' hsub
        have ha := a.property
        simp only [List.mem_map] at ha
        obtain ⟨_, ⟨q, hq, rfl⟩, hqEq⟩ := ha
        rw [← hqEq] at hsub
        exact patNoBindFk_sound q u bs' (hAll q hq) hsub
  | .array ps, v, bs, hnb, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map] at hm
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map] at hm
      split at hm
      · simp at hm
      · have hAll := patListNoBindFk_mem hnb
        apply matchListWith_noBindFk _ vs bs _ hm
        intro a _ u bs' hsub
        have ha := a.property
        simp only [List.mem_map] at ha
        obtain ⟨_, ⟨q, hq, rfl⟩, hqEq⟩ := ha
        rw [← hqEq] at hsub
        exact patNoBindFk_sound q u bs' (hAll q hq) hsub
  | .repeat p n, v, bs, hnb, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map] at hm
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map] at hm
      split at hm
      · simp at hm
      · apply matchListWith_noBindFk _ vs bs _ hm
        intro _ _ u bs' hsub
        exact patNoBindFk_sound p u bs' hnb hsub
  | .construct t c ps, v, bs, hnb, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ =>
      simp [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map] at hm
    | construct nm ct vs =>
      simp only [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map] at hm
      split at hm
      · simp at hm
      · have hAll := patListNoBindFk_mem hnb
        apply matchListWith_noBindFk _ vs bs _ hm
        intro a _ u bs' hsub
        have ha := a.property
        simp only [List.mem_map] at ha
        obtain ⟨_, ⟨q, hq, rfl⟩, hqEq⟩ := ha
        rw [← hqEq] at hsub
        exact patNoBindFk_sound q u bs' (hAll q hq) hsub
  | .constructAs _ t c ps, v, bs, hnb, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ =>
      simp [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map] at hm
    | construct nm ct vs =>
      simp only [World.matchPattern, matchPatternWith, Lower.qualifyPat, Generic.Pattern.map] at hm
      split at hm
      · simp at hm
      · have hAll := patListNoBindFk_mem hnb
        apply matchListWith_noBindFk _ vs bs _ hm
        intro a _ u bs' hsub
        have ha := a.property
        simp only [List.mem_map] at ha
        obtain ⟨_, ⟨q, hq, rfl⟩, hqEq⟩ := ha
        rw [← hqEq] at hsub
        exact patNoBindFk_sound q u bs' (hAll q hq) hsub
  | .global _ _, _, _, hnb, _ | .orElse _ _ _, _, _, hnb, _ | .load _, _, _, hnb, _
  | .record _ _, _, _, hnb, _ => by cases hnb
termination_by pat _ _ _ _ => sizeOf pat
decreasing_by
  all_goals simp_wf
  all_goals first | omega | skip
  all_goals try have := List.sizeOf_lt_of_mem hq
  all_goals try simp_all only [Generic.Pattern.tuple.sizeOf_spec, Generic.Pattern.array.sizeOf_spec,
    Generic.Pattern.construct.sizeOf_spec, Generic.Pattern.constructAs.sizeOf_spec]
  all_goals omega

mutual
/-- Check that expression `e` never inspects any variable in `fkNames` and only forwards `fkNames`
into `fkTy` parameter positions of calls marked `true` by `fkMaskOf`. -/
def checkExprNoFkUse (fkMaskOf : String → List Bool) (fkNames : List String) : Lower.Expr → Bool
  | .literal _ => true
  | .var x => !fkNames.contains x
  | .tuple xs | .array xs | .construct _ (some []) _ xs | .builtin _ xs =>
    checkExprListNoFkUse fkMaskOf fkNames xs
  | .repeat x _ | .index x _ | .slice x _ _ | .project x _ | .store x | .load x
  | .hint _ x _ | .neg x => checkExprNoFkUse fkMaskOf fkNames x
  | .binary _ x y =>
    checkExprNoFkUse fkMaskOf fkNames x && checkExprNoFkUse fkMaskOf fkNames y
  | .letValue pat rhs rest =>
    patNoBindFk fkNames pat &&
    checkExprNoFkUse fkMaskOf fkNames rhs &&
    checkExprNoFkUse fkMaskOf fkNames rest
  | .matchValue scrut arms =>
    checkExprNoFkUse fkMaskOf fkNames scrut &&
    checkArmsNoFkUse fkMaskOf fkNames arms
  | .call callee (some []) args =>
    let mask := fkMaskOf (qualifyName callee)
    if mask.isEmpty then
      checkExprListNoFkUse fkMaskOf fkNames args
    else
      (args.length == mask.length) && checkCallArgsNoFkUse fkMaskOf fkNames args mask
  | _ => false

def checkExprListNoFkUse (fkMaskOf : String → List Bool) (fkNames : List String) :
    List Lower.Expr → Bool
  | [] => true
  | x :: xs => checkExprNoFkUse fkMaskOf fkNames x && checkExprListNoFkUse fkMaskOf fkNames xs

def checkCallArgsNoFkUse (fkMaskOf : String → List Bool) (fkNames : List String) :
    List Lower.Expr → List Bool → Bool
  | [], [] => true
  | a :: as, true :: ms =>
    (match a with | .var x => fkNames.contains x | _ => false) &&
    checkCallArgsNoFkUse fkMaskOf fkNames as ms
  | a :: as, false :: ms =>
    checkExprNoFkUse fkMaskOf fkNames a && checkCallArgsNoFkUse fkMaskOf fkNames as ms
  | _, _ => false

def checkArmsNoFkUse (fkMaskOf : String → List Bool) (fkNames : List String) :
    List (Lower.Pat × Lower.Expr) → Bool
  | [] => true
  | (pat, body) :: rest =>
    patNoBindFk fkNames pat &&
    checkExprNoFkUse fkMaskOf fkNames body &&
    checkArmsNoFkUse fkMaskOf fkNames rest
end

/-- Whole-program opacity check on `fns` for `fkTy`: every function with distinct parameter names
is plain and only forwards `fkTy` parameters parametrically (including bound `fixed_ixvm.*`
functions, whose bodies do not reference their `fk` parameter at all). -/
def checkProgramNoFkUse (fns : List Fn) (fkTy : Lower.Ty) : Bool :=
  decide ((fns.map (·.name)).Nodup) &&
  fns.all fun f =>
    decide ((f.params.map Prod.fst).Nodup) &&
    Lower.isPlainExpr f.body &&
    checkExprNoFkUse (fkMaskOf fns fkTy) (fkParamNames fkTy f) f.body

/-- Environment relation during opaque `FixedKeyBox` replacement: variables in `fkNames` map to
`wNew` in `env2`, while all other variables are heap-ordered in `h1` and address-shifted in `env2`. -/
def LocRelFk (midLen Δ : Nat) (h1 : Heap GLF) (fkNames : List String) (wNew : SourceValue GLF)
    (env1 env2 : Environment GLF Nat) : Prop :=
  ∀ nm,
    (nm ∈ fkNames → env2.find? (·.1 == nm) = some (nm, wNew)) ∧
    (nm ∉ fkNames →
      ∀ v1, env1.find? (·.1 == nm) = some (nm, v1) →
        HeapOrdered.HeapOrdered h1 h1.length v1 ∧
        env2.find? (·.1 == nm) = some (nm, v1.mapAddress (shiftGe midLen Δ)))

private theorem LocRelFk.mono {midLen Δ : Nat} {h1 h1' : Heap GLF} {fkNames : List String}
    {wNew : SourceValue GLF} {env1 env2 : Environment GLF Nat}
    (ext : Heap.Extends h1 h1') (hrel : LocRelFk midLen Δ h1 fkNames wNew env1 env2) :
    LocRelFk midLen Δ h1' fkNames wNew env1 env2 := by
  intro nm
  refine ⟨(hrel nm).1, fun hnot v1 hv1 => ?_⟩
  obtain ⟨ho, hv2⟩ := (hrel nm).2 hnot v1 hv1
  exact ⟨heapOrdered_extends ext ho, hv2⟩

private theorem find?_append_none_of_not_mem {xs : Environment GLF Nat} {nm : String}
    (h : ∀ p ∈ xs, p.1 ≠ nm) : xs.find? (·.1 == nm) = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have hne : (hd.1 == nm) = false := beq_false_of_ne (h hd List.mem_cons_self)
    simp only [List.find?_cons, hne]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem find?_append_eq {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs ++ ys).find? p = match xs.find? p with | some a => some a | none => ys.find? p := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p x <;> [exact ih; rfl]

private theorem LocRelFk.prepend {midLen Δ : Nat} {h1 : Heap GLF} {fkNames : List String}
    {wNew : SourceValue GLF} {env1 env2 bs : Environment GLF Nat}
    (hrel : LocRelFk midLen Δ h1 fkNames wNew env1 env2)
    (hnb : ∀ p ∈ bs, p.1 ∉ fkNames)
    (hobs : ∀ p ∈ bs, HeapOrdered.HeapOrdered h1 h1.length p.2) :
    LocRelFk midLen Δ h1 fkNames wNew (bs ++ env1)
      (bs.map (fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ))) ++ env2) := by
  intro nm
  refine ⟨fun hmem => ?_, fun hnot v1 hv1 => ?_⟩
  · have hnone : (bs.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ))).find? (·.1 == nm) = none := by
      apply find?_append_none_of_not_mem
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      intro heq
      exact hnb q hq (heq ▸ hmem)
    rw [find?_append_eq, hnone]
    exact (hrel nm).1 hmem
  · rw [find?_append_eq] at hv1
    rw [find?_append_eq]
    cases hb : bs.find? (·.1 == nm) with
    | some p =>
      rw [hb, Option.some.injEq] at hv1
      subst hv1
      have h1 := find?_map_val (f := shiftGe midLen Δ) hb
      rw [h1]
      exact ⟨hobs _ (List.mem_of_find?_eq_some hb), rfl⟩
    | none =>
      rw [hb] at hv1
      have hnone : (bs.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ))).find? (·.1 == nm) = none := by
        apply find?_append_none_of_not_mem
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        intro heq
        have hfb : (q.1 == nm) = true := beq_iff_eq.mpr heq
        have hsome := List.find?_eq_none.mp hb q hq
        exact hsome hfb
      rw [hnone]
      exact (hrel nm).2 hnot v1 hv1

/-- World readiness condition for substituting `wNew` into `fkTy` parameter positions of `fns`. -/
def WorldPreparedFnsOk (world : World GLF) (fns : List Fn) (fkTy : Lower.Ty)
    (wNew : SourceValue GLF) : Prop :=
  ∀ g ∈ fns, ∀ args1 args2,
    world.prepare (qualified g.name) args1 =
      .ok ([], (g.params.map Prod.fst).zip args1, qualifyExprF GLF g.body) →
    args2.length = args1.length →
    (∀ (i : Nat) (a1 a2 : SourceValue GLF) (p : String × Lower.Ty),
      args1[i]? = some a1 → args2[i]? = some a2 → g.params[i]? = some p →
      (p.2 = fkTy → a2 = wNew) ∧
      (p.2 ≠ fkTy → ∃ f : Nat → Nat, a2 = a1.mapAddress f)) →
    world.prepare (qualified g.name) args2 =
      .ok ([], (g.params.map Prod.fst).zip args2, qualifyExprF GLF g.body)

theorem worldPreparedFnsOk_unfusedWorldExcept (skip : List String) (s : Generic.Source GLF)
    {fns : List Fn} (fkTy : Lower.Ty) (wNew : SourceValue GLF)
    (hnd : (fns.map (·.name)).Nodup) :
    WorldPreparedFnsOk (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) fns fkTy wNew := by
  intro g hg args1 args2 hp hlen _
  have hfind : fns.find? (fun f => qualified f.name == qualified g.name) = some g := by
    clear hp hlen
    induction fns with
    | nil => cases hg
    | cons f rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hg with rfl | hg'
      · simp
      · have hne : f.name ≠ g.name := fun h => hnd.1 (h ▸ List.mem_map_of_mem hg')
        have hqne : (qualified f.name == qualified g.name) = false :=
          beq_false_of_ne (fun h => hne (InlineFuseProof.qualified_inj h))
        simp only [List.find?_cons, hqne]
        exact ih hnd.2 hg'
  unfold InlineFuseDriverBridge.unfusedWorldExcept InlineFuseProof.overlayWorld at hp ⊢
  dsimp only at hp ⊢
  simp only [hfind] at hp ⊢
  rw [hlen]
  by_cases hok : (args1.length == g.params.length) = true
  · simp only [hok, ↓reduceIte]
  · simp [hok] at hp

/-- Typed function check against `s`: verifies `typeParams.isEmpty`, full qualified parameter types,
and exact body equality. -/
def checkFnTypedSource (s : Generic.Source GLF) (g : Fn) : Bool :=
  match s.program.findFunction? (qualified g.name) with
  | some f =>
    f.typeParams.isEmpty &&
    (f.params == g.params.map (fun p => (p.1, Lower.qualifyTy p.2))) &&
    (f.body == qualifyExprF GLF g.body)
  | none => false

private theorem checkFunction_of_checkFnTypedSource {s : Generic.Source GLF} {g : Fn}
    (h : checkFnTypedSource s g = true) : World.checkFunction s g = true := by
  unfold checkFnTypedSource at h
  unfold World.checkFunction
  cases hff : s.program.findFunction? (qualified g.name) with
  | none => simp [hff] at h
  | some f0 =>
    simp only [hff, Bool.and_eq_true, beq_iff_eq] at h ⊢
    refine ⟨⟨h.1.1, ?_⟩, h.2⟩
    rw [h.1.2, List.map_map]
    rfl

theorem worldPreparedFnsOk_source (s : Generic.Source GLF) {fns : List Fn} {fkTy : Lower.Ty}
    {wNew : SourceValue GLF}
    (hHas : fns.all (checkFnTypedSource s) = true)
    (hNewTy : wNew.type = (Lower.qualifyTy fkTy).toCore)
    (hNewWf : Generic.wellFormed s.program.enum? wNew = true) :
    WorldPreparedFnsOk s.world fns fkTy wNew := by
  intro g hg args1 args2 hp hlen hrel
  have hchk := List.all_eq_true.mp hHas g hg
  unfold checkFnTypedSource at hchk
  simp only [Generic.Source.world, Generic.sourceWorld] at hp ⊢
  cases hff : s.program.findFunction? (qualified g.name) with
  | none => simp [hff] at hchk
  | some f0 =>
    simp only [hff, Bool.and_eq_true, beq_iff_eq] at hchk
    have hof : Generic.Instance.ofSymbol (qualified g.name) = .ok ⟨qualified g.name, []⟩ := by
      have hnd := InlineFuseDriverBridge.head?_ne_dollar_of_qualified g.name
      cases hl : (qualified g.name).toList with
      | nil => simp [Generic.Instance.ofSymbol, hl]
      | cons c _ =>
        rw [hl] at hnd
        have hc : c ≠ '$' := by simpa using hnd
        simp [Generic.Instance.ofSymbol, hl, hc]
    have htp : f0.typeParams = [] := List.isEmpty_iff.mp hchk.1.1
    cases hsf : s.program.sourceFunction? (qualified g.name) with
    | none =>
      simp [Generic.Program.sourceFunction?, hof, hff, htp, Generic.arguments, Except.toOption] at hsf
    | some sf =>
      simp only [hsf] at hp ⊢
      simp only [Generic.Program.sourceFunction?, hof, hff, htp, Generic.arguments,
        Except.toOption, bind, Option.bind, Except.bind, pure, Except.pure, List.length_nil,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.zip_nil_right,
        Option.some.injEq] at hsf
      subst hsf
      simp only [Generic.SourceFunction.prepare] at hp ⊢
      split at hp
      · next hcond =>
        obtain ⟨htys, hwf⟩ := hcond
        simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨_, hzip, hbody⟩ := hp
        have hpEq : f0.params = g.params.map (fun p => (p.1, Lower.qualifyTy p.2)) := hchk.1.2
        have hlen1 : args1.length = g.params.length := by
          have := congrArg List.length htys
          simp [hpEq] at this
          exact this.symm
        have htys2 : (List.map (fun x => (x.1, (x.2.subst []).toCore)) f0.params).map Prod.snd =
            args2.map Value.type := by
          rw [htys]
          apply List.ext_getElem
          · simp [hlen]
          · intro i hi1 hi2
            simp only [List.length_map] at hi1 hi2
            have hiG : i < g.params.length := by omega
            have ha1 : args1[i]? = some args1[i] := List.getElem?_eq_getElem hi1
            have ha2 : args2[i]? = some args2[i] := List.getElem?_eq_getElem hi2
            have hgp : g.params[i]? = some g.params[i] := List.getElem?_eq_getElem hiG
            obtain ⟨hfk, hnot⟩ := hrel i args1[i] args2[i] g.params[i] ha1 ha2 hgp
            simp only [List.getElem_map]
            by_cases htyFk : g.params[i].2 = fkTy
            · rw [hfk htyFk, hNewTy]
              have hty1 : (args1.map Value.type)[i]? = some (args1[i]).type := by
                rw [List.getElem?_map, ha1]; rfl
              rw [← htys, hpEq, List.getElem?_map, List.getElem?_map, List.getElem?_map, hgp] at hty1
              simp only [Option.map_some, Generic.Ty.subst_nil, htyFk, Option.some.injEq] at hty1
              exact hty1.symm
            · obtain ⟨f, hfEq⟩ := hnot htyFk
              rw [hfEq, Aiur.Value.type_mapAddress]
        have hwf2 : (args2.map (Generic.wellFormed s.program.enum?)).all id = true := by
          rw [List.all_eq_true]
          intro b hb
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          simp only [List.length_map] at hi
          have hi1 : i < args1.length := by omega
          have hiG : i < g.params.length := by omega
          obtain ⟨hfk, hnot⟩ := hrel i args1[i] args2[i] g.params[i]
            (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hiG)
          simp only [List.getElem_map, id_eq]
          by_cases htyFk : g.params[i].2 = fkTy
          · rw [hfk htyFk]; exact hNewWf
          · obtain ⟨f, hfEq⟩ := hnot htyFk
            rw [hfEq, generic_wellFormed_mapAddress]
            exact List.all_eq_true.mp hwf _ (List.mem_map_of_mem (List.getElem_mem hi1))
        simp only [htys2, hwf2, and_self, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, true_and]
        refine ⟨?_, hbody⟩
        have hfst : List.map Prod.fst (List.map (fun x => (x.1, (x.2.subst []).toCore)) f0.params) =
            g.params.map Prod.fst := by
          simp [hpEq, List.map_map, Function.comp_def]
        rw [hfst]
      · cases hp

private theorem locRelFk_of_zip {midLen Δ : Nat} {h1 : Heap GLF} {fkTy : Lower.Ty}
    {wNew : SourceValue GLF} {f : Fn} {args1 args2 : List (SourceValue GLF)}
    (hnd : (f.params.map Prod.fst).Nodup)
    (hlen1 : args1.length = f.params.length)
    (hlen2 : args2.length = f.params.length)
    (hrel : ∀ (i : Nat) (a1 a2 : SourceValue GLF) (p : String × Lower.Ty),
      args1[i]? = some a1 → args2[i]? = some a2 → f.params[i]? = some p →
      (p.2 = fkTy → a2 = wNew) ∧
      (p.2 ≠ fkTy → HeapOrdered.HeapOrdered h1 h1.length a1 ∧ a2 = a1.mapAddress (shiftGe midLen Δ))) :
    LocRelFk midLen Δ h1 (fkParamNames fkTy f) wNew
      ((f.params.map Prod.fst).zip args1) ((f.params.map Prod.fst).zip args2) := by
  intro nm
  have hfst2 : ((f.params.map Prod.fst).zip args2).map Prod.fst = f.params.map Prod.fst :=
    List.map_fst_zip (by simp [hlen2])
  refine ⟨fun hmem => ?_, fun hnot v1 hv1 => ?_⟩
  · simp only [fkParamNames, List.mem_map, List.mem_filter, beq_iff_eq] at hmem
    obtain ⟨p, ⟨hpMem, hpTy⟩, rfl⟩ := hmem
    obtain ⟨i, hi, hpGet⟩ := List.mem_iff_getElem.mp hpMem
    have ha1 : args1[i]? = some args1[i] := List.getElem?_eq_getElem (by omega)
    have ha2 : args2[i]? = some args2[i] := List.getElem?_eq_getElem (by omega)
    have hgp : f.params[i]? = some p := by rw [List.getElem?_eq_getElem hi, hpGet]
    have ha2Eq : args2[i] = wNew := (hrel i args1[i] args2[i] p ha1 ha2 hgp).1 hpTy
    have hzipMem : (p.1, wNew) ∈ (f.params.map Prod.fst).zip args2 := by
      refine List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; simp [hlen2]; exact hi, ?_⟩
      rw [List.getElem_zip]
      exact Prod.ext (by simp [hpGet]) ha2Eq
    exact DirectEntryOrd.find_of_nodup (by rw [hfst2]; exact hnd) hzipMem
  · have hmem1 := List.mem_of_find?_eq_some hv1
    obtain ⟨i, hi, hget1⟩ := List.mem_iff_getElem.mp hmem1
    rw [List.length_zip] at hi
    simp only [List.length_map, hlen1, Nat.min_self] at hi
    rw [List.getElem_zip] at hget1
    simp only [List.getElem_map, Prod.mk.injEq] at hget1
    obtain ⟨hnmEq, hv1Eq⟩ := hget1
    have hgp : f.params[i]? = some f.params[i] := List.getElem?_eq_getElem hi
    have hnotTy : f.params[i].2 ≠ fkTy := by
      intro hty
      apply hnot
      simp only [fkParamNames, List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨f.params[i], ⟨List.getElem_mem hi, hty⟩, hnmEq⟩
    have ha1 : args1[i]? = some v1 := by rw [List.getElem?_eq_getElem (by omega), hv1Eq]
    have ha2 : args2[i]? = some args2[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨ho, ha2Eq⟩ := (hrel i v1 args2[i] f.params[i] ha1 ha2 hgp).2 hnotTy
    have hzipMem : (nm, v1.mapAddress (shiftGe midLen Δ)) ∈ (f.params.map Prod.fst).zip args2 := by
      refine List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; simp [hlen2]; exact hi, ?_⟩
      rw [List.getElem_zip]
      exact Prod.ext (by simp [hnmEq]) ha2Eq
    exact ⟨ho, DirectEntryOrd.find_of_nodup (by rw [hfst2]; exact hnd) hzipMem⟩

private theorem selectArm_replaceFk {midLen Δ : Nat} {world : World GLF} {h1 h2 : Heap GLF}
    (hr : HeapShiftRel midLen Δ h1 h2) {fkMaskOf : String → List Bool} {fkNames : List String}
    {v : SourceValue GLF} {arms : List (Lower.Pat × Lower.Expr)}
    {bs : Environment GLF Nat} {bodyQ : Generic.Expr GLF}
    (hov : HeapOrdered.HeapOrdered h1 h1.length v)
    (hchk : checkArmsNoFkUse fkMaskOf fkNames arms = true)
    (hsel : SourceSemantics.selectArm world [] h1 v
      (arms.map fun arm => (Generic.Pattern.map Nat.cast (Lower.qualifyPat arm.1),
        qualifyExprF GLF arm.2)) = .ok (some (bs, bodyQ))) :
    ∃ (pat : Lower.Pat) (body : Lower.Expr),
      (pat, body) ∈ arms ∧
      bodyQ = qualifyExprF GLF body ∧
      checkExprNoFkUse fkMaskOf fkNames body = true ∧
      (∀ p ∈ bs, p.1 ∉ fkNames) ∧
      (∀ p ∈ bs, HeapOrdered.HeapOrdered h1 h1.length p.2) ∧
      SourceSemantics.selectArm world [] h2 (v.mapAddress (shiftGe midLen Δ))
        (arms.map fun arm => (Generic.Pattern.map Nat.cast (Lower.qualifyPat arm.1),
          qualifyExprF GLF arm.2)) =
        .ok (some (bs.map fun p => (p.1, p.2.mapAddress (shiftGe midLen Δ)), qualifyExprF GLF body)) := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm] at hsel
  | cons arm rest ih =>
    rcases arm with ⟨pat, armBody⟩
    simp only [checkArmsNoFkUse, Bool.and_eq_true] at hchk
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel ⊢
    cases hm : world.matchPattern [] h1 (Generic.Pattern.map Nat.cast (Lower.qualifyPat pat)) v with
    | error e => simp [hm] at hsel
    | ok opt =>
      rw [hm] at hsel
      obtain ⟨hm2, ho⟩ := matchPatternWith_mapAddress hr world.constant world.constDepth []
        (Generic.Pattern.map Nat.cast (Lower.qualifyPat pat)) v opt hov hm
      change world.matchPattern [] h2 (Generic.Pattern.map Nat.cast (Lower.qualifyPat pat))
        (v.mapAddress (shiftGe midLen Δ)) = _ at hm2
      rw [hm2]
      cases opt with
      | some bs' =>
        simp only [Option.map_some, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
          Prod.mk.injEq] at hsel ⊢
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨pat, armBody, List.mem_cons_self, rfl, hchk.1.2,
          patNoBindFk_sound pat v bs' hchk.1.1 hm, ho bs' rfl, ⟨rfl, rfl⟩⟩
      | none =>
        simp only [Option.map_none] at hsel ⊢
        obtain ⟨p0, b0, hmem, hEq, hbc, hnb, hobs, hsel2⟩ := ih hchk.2 hsel
        exact ⟨p0, b0, List.mem_cons_of_mem _ hmem, hEq, hbc, hnb, hobs, hsel2⟩

/-- **Opaque `FixedKeyBox` Value Replacement** on `wBig`: lifts an accepted `EvalFn` with
arbitrary runtime `wOld` (e.g. `&Prog::D_FixedKeyBox::Nil`) on heap `mid` to an accepted `EvalFn`
with `wNew` (e.g. `&vFkBox`) on `mid ++ boxCells`, shifting all newly allocated addresses upward by
`boxCells.length` while leaving all `HeapOrdered mid mid.length` arguments untouched. -/
theorem evalFn_replace_opaque_ptr {world : World GLF} {fns : List Fn} {fkTy : Lower.Ty}
    {wNew : SourceValue GLF} {mid boxCells : Heap GLF}
    (hMap : WorldMapAddrOk world)
    (hHasFns : InlineFuseProof.WorldHasFns world fns)
    (hPrep : WorldPreparedFnsOk world fns fkTy wNew)
    (hNoFk : checkProgramNoFkUse fns fkTy = true)
    {g : Fn} (hg : g ∈ fns)
    {args1 args2 : List (SourceValue GLF)} {r : SourceValue GLF} {h1' : Heap GLF}
    (hlen1 : args1.length = g.params.length)
    (hlen2 : args2.length = g.params.length)
    (hargsRel : ∀ (i : Nat) (a1 a2 : SourceValue GLF) (p : String × Lower.Ty),
      args1[i]? = some a1 → args2[i]? = some a2 → g.params[i]? = some p →
      (p.2 = fkTy → a2 = wNew) ∧
      (p.2 ≠ fkTy → HeapOrdered.HeapOrdered mid mid.length a1 ∧
        a2 = a1.mapAddress (shiftGe mid.length boxCells.length)))
    (ev : EvalFn world (qualified g.name) args1 mid r h1') :
    ∃ h2', HeapShiftRel mid.length boxCells.length h1' h2' ∧
      HeapOrdered.HeapOrdered h1' h1'.length r ∧
      EvalFn world (qualified g.name) args2 (mid ++ boxCells)
        (r.mapAddress (shiftGe mid.length boxCells.length)) h2' := by
  simp only [checkProgramNoFkUse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hNoFk
  obtain ⟨hndFns, hAllFns⟩ := hNoFk
  set midLen := mid.length
  set Δ := boxCells.length
  have hMain : ∀ (d : Nat),
      ∀ (f : Fn), f ∈ fns →
      ∀ (as1 as2 : List (SourceValue GLF)) (h1 h2 h1' : Heap GLF) (res : SourceValue GLF),
        HeapShiftRel midLen Δ h1 h2 →
        as1.length = f.params.length →
        as2.length = f.params.length →
        (∀ (i : Nat) (a1 a2 : SourceValue GLF) (p : String × Lower.Ty),
          as1[i]? = some a1 → as2[i]? = some a2 → f.params[i]? = some p →
          (p.2 = fkTy → a2 = wNew) ∧
          (p.2 ≠ fkTy → HeapOrdered.HeapOrdered h1 h1.length a1 ∧
            a2 = a1.mapAddress (shiftGe midLen Δ))) →
        EvalFnN world d (qualified f.name) as1 h1 res h1' →
        ∃ h2', HeapShiftRel midLen Δ h1' h2' ∧
          HeapOrdered.HeapOrdered h1' h1'.length res ∧
          EvalFn world (qualified f.name) as2 h2 (res.mapAddress (shiftGe midLen Δ)) h2' := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ihD =>
      have hExpr :
          ∀ (fkNames : List String) (e : Lower.Expr) (env1 env2 : Environment GLF Nat)
            (h1 h2 h1' : Heap GLF) (res : SourceValue GLF),
            checkExprNoFkUse (fkMaskOf fns fkTy) fkNames e = true →
            HeapShiftRel midLen Δ h1 h2 →
            LocRelFk midLen Δ h1 fkNames wNew env1 env2 →
            EvalExprN world d [] env1 (qualifyExprF GLF e) h1 res h1' →
            ∃ h2', HeapShiftRel midLen Δ h1' h2' ∧
              HeapOrdered.HeapOrdered h1' h1'.length res ∧
              EvalExpr world [] env2 (qualifyExprF GLF e) h2
                (res.mapAddress (shiftGe midLen Δ)) h2' := by
        intro fkNames e
        have hBySize : ∀ (n : Nat) (e : Lower.Expr), sizeOf e = n →
            ∀ (env1 env2 : Environment GLF Nat) (h1 h2 h1' : Heap GLF) (res : SourceValue GLF),
              checkExprNoFkUse (fkMaskOf fns fkTy) fkNames e = true →
              HeapShiftRel midLen Δ h1 h2 →
              LocRelFk midLen Δ h1 fkNames wNew env1 env2 →
              EvalExprN world d [] env1 (qualifyExprF GLF e) h1 res h1' →
              ∃ h2', HeapShiftRel midLen Δ h1' h2' ∧
                HeapOrdered.HeapOrdered h1' h1'.length res ∧
                EvalExpr world [] env2 (qualifyExprF GLF e) h2
                  (res.mapAddress (shiftGe midLen Δ)) h2' := by
          intro n
          induction n using Nat.strongRecOn with
          | _ n ihS =>
            have hList : ∀ (es : List Lower.Expr),
                (∀ x ∈ es, sizeOf x < n) →
                ∀ (env1 env2 : Environment GLF Nat) (h1 h2 h1' : Heap GLF)
                  (vs : List (SourceValue GLF)),
                  checkExprListNoFkUse (fkMaskOf fns fkTy) fkNames es = true →
                  HeapShiftRel midLen Δ h1 h2 →
                  LocRelFk midLen Δ h1 fkNames wNew env1 env2 →
                  EvalArgsN world d [] env1 (es.map (qualifyExprF GLF)) h1 vs h1' →
                  ∃ h2', HeapShiftRel midLen Δ h1' h2' ∧
                    (∀ u ∈ vs, HeapOrdered.HeapOrdered h1' h1'.length u) ∧
                    EvalArgs world [] env2 (es.map (qualifyExprF GLF)) h2
                      (vs.map (Value.mapAddress (shiftGe midLen Δ))) h2' := by
              intro es
              induction es with
              | nil =>
                intro _ _ env2 h1 h2 _ _ _ hr _ evA
                cases evA
                exact ⟨h2, hr, (fun _ h => by cases h), SourceSemantics.EvalArgs.nil⟩
              | cons a rest ihL =>
                intro hsz env1 env2 h1 h2 h1' vs hchk hr hloc evA
                simp only [checkExprListNoFkUse, Bool.and_eq_true] at hchk
                simp only [List.map_cons] at evA ⊢
                cases evA with
                | cons evH evT =>
                  obtain ⟨hm2, hrm, hoh, evH'⟩ :=
                    ihS (sizeOf a) (hsz a List.mem_cons_self) a rfl env1 env2 h1 h2 _ _
                      hchk.1 hr hloc evH
                  obtain ⟨h2', hr', hot, evT'⟩ :=
                    ihL (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) env1 env2 _ hm2 h1' _
                      hchk.2 hrm (hloc.mono evH.heap_extends) evT
                  refine ⟨h2', hr', fun u hu => ?_, .cons evH' evT'⟩
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact heapOrdered_extends evT.heap_extends hoh
                  · exact hot u hu'
            intro e hesz env1 env2 h1 h2 h1' res hchk hr hloc evE
            cases e with
            | literal x =>
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE
              exact ⟨h2, hr, HeapOrdered.HeapOrdered.field _ _,
                by simpa [Value.mapAddress] using (SourceSemantics.EvalExpr.literal (world := world) (types := []) (locals := env2) (heap := h2))⟩
            | var x =>
              simp only [checkExprNoFkUse, Bool.not_eq_true'] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE with
              | var hlk =>
                have hnot : x ∉ fkNames := fun hm => by
                  rw [List.contains_iff_mem.mpr hm] at hchk; cases hchk
                obtain ⟨ho, hlk2⟩ := (hloc x).2 hnot res hlk
                exact ⟨h2, hr, ho, .var hlk2⟩
            | tuple xs =>
              simp only [checkExprNoFkUse] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map, List.map_map] at evE ⊢
              cases evE with
              | tuple evA =>
                have hsz : ∀ x ∈ xs, sizeOf x < n := fun x hx => by
                  have := List.sizeOf_lt_of_mem hx; subst hesz; simp [Generic.Expr.tuple.sizeOf_spec]; omega
                obtain ⟨h2', hr', hovs', evA'⟩ := hList xs hsz env1 env2 h1 h2 h1' _ hchk hr hloc evA
                change EvalArgs world [] env2 (xs.map (Generic.Expr.map Nat.cast ∘ Lower.qualifyExpr)) _ _ _ at evA'
                exact ⟨h2', hr', (by unfold HeapOrdered.HeapOrdered; exact hovs'),
                  by simpa [Value.mapAddress] using SourceSemantics.EvalExpr.tuple evA'⟩
            | array xs =>
              simp only [checkExprNoFkUse] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map, List.map_map] at evE ⊢
              cases evE with
              | array evA =>
                have hsz : ∀ x ∈ xs, sizeOf x < n := fun x hx => by
                  have := List.sizeOf_lt_of_mem hx; subst hesz; simp [Generic.Expr.array.sizeOf_spec]; omega
                obtain ⟨h2', hr', hovs', evA'⟩ := hList xs hsz env1 env2 h1 h2 h1' _ hchk hr hloc evA
                change EvalArgs world [] env2 (xs.map (Generic.Expr.map Nat.cast ∘ Lower.qualifyExpr)) _ _ _ at evA'
                exact ⟨h2', hr', (by unfold HeapOrdered.HeapOrdered; exact hovs'),
                  by simpa [Value.mapAddress] using SourceSemantics.EvalExpr.array evA'⟩
            | «repeat» x k =>
              simp only [checkExprNoFkUse] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE with
              | «repeat» evX =>
                have hsz : sizeOf x < n := by subst hesz; simp [Generic.Expr.repeat.sizeOf_spec]; omega
                obtain ⟨h2', hr', hox, evX'⟩ := ihS _ hsz x rfl env1 env2 h1 h2 h1' _ hchk hr hloc evX
                refine ⟨h2', hr', ?_,
                  by simpa [Value.mapAddress, List.map_replicate, qualifyExprF] using SourceSemantics.EvalExpr.«repeat» evX'⟩
                unfold HeapOrdered.HeapOrdered
                intro u hu; rw [List.eq_of_mem_replicate hu]; exact hox
            | index x k =>
              simp only [checkExprNoFkUse] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE with
              | index evX hproj =>
                have hsz : sizeOf x < n := by subst hesz; simp [Generic.Expr.index.sizeOf_spec]; omega
                obtain ⟨h2', hr', hox, evX'⟩ := ihS _ hsz x rfl env1 env2 h1 h2 h1' _ hchk hr hloc evX
                obtain ⟨hproj', hor'⟩ := projectValue_mapAddress hox hproj
                exact ⟨h2', hr', hor', .index evX' hproj'⟩
            | slice x a b =>
              simp only [checkExprNoFkUse] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE with
              | slice evX hsl =>
                have hsz : sizeOf x < n := by subst hesz; simp [Generic.Expr.slice.sizeOf_spec]; omega
                obtain ⟨h2', hr', hox, evX'⟩ := ihS _ hsz x rfl env1 env2 h1 h2 h1' _ hchk hr hloc evX
                obtain ⟨hsl', hor'⟩ := sliceValue_mapAddress hox hsl
                exact ⟨h2', hr', hor', .slice evX' hsl'⟩
            | project x k =>
              simp only [checkExprNoFkUse] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE with
              | project evX hproj =>
                have hsz : sizeOf x < n := by subst hesz; simp [Generic.Expr.project.sizeOf_spec]; omega
                obtain ⟨h2', hr', hox, evX'⟩ := ihS _ hsz x rfl env1 env2 h1 h2 h1' _ hchk hr hloc evX
                obtain ⟨hproj', hor'⟩ := projectValue_mapAddress hox hproj
                exact ⟨h2', hr', hor', .project evX' hproj'⟩
            | store x =>
              simp only [checkExprNoFkUse] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE with
              | store evX =>
                rename_i inputS middleS
                have hsz : sizeOf x < n := by subst hesz; simp [Generic.Expr.store.sizeOf_spec]
                obtain ⟨hm2, hrm, hox, evX'⟩ := ihS _ hsz x rfl env1 env2 h1 h2 _ _ hchk hr hloc evX
                have hshift : shiftGe midLen Δ middleS.length = hm2.length := by
                  rw [shiftGe_ge hrm.le_len, hrm.len_eq]
                refine ⟨hm2 ++ [inputS.mapAddress (shiftGe midLen Δ)], hrm.snoc _,
                  HeapOrdered.HeapOrdered.ptr_snoc _ hox (by simp), ?_⟩
                simpa [Value.mapAddress, Aiur.Value.type_mapAddress, hshift, qualifyExprF] using SourceSemantics.EvalExpr.store evX'
            | load x =>
              simp only [checkExprNoFkUse] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE with
              | load evX hld =>
                have hsz : sizeOf x < n := by subst hesz; simp [Generic.Expr.load.sizeOf_spec]
                obtain ⟨h2', hr', hox, evX'⟩ := ihS _ hsz x rfl env1 env2 h1 h2 h1' _ hchk hr hloc evX
                obtain ⟨hld', hor'⟩ := hr'.load hox hld
                exact ⟨h2', hr', hor', .load evX' hld'⟩
            | hint ty x ch =>
              simp only [checkExprNoFkUse] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE with
              | hint evX hty =>
                have hsz : sizeOf x < n := by subst hesz; simp [Generic.Expr.hint.sizeOf_spec]; omega
                obtain ⟨h2', hr', _, evX'⟩ := ihS _ hsz x rfl env1 env2 h1 h2 h1' _ hchk hr hloc evX
                refine ⟨h2', hr', constant_toValue_heapOrdered _ _ _, ?_⟩
                rw [constant_toValue_mapAddress]
                exact .hint evX' hty
            | neg x =>
              simp only [checkExprNoFkUse] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE with
              | neg evX hneg =>
                have hsz : sizeOf x < n := by subst hesz; simp [Generic.Expr.neg.sizeOf_spec]
                obtain ⟨h2', hr', _, evX'⟩ := ihS _ hsz x rfl env1 env2 h1 h2 h1' _ hchk hr hloc evX
                obtain ⟨hneg', hor'⟩ := evalNeg_mapAddress hneg
                exact ⟨h2', hr', hor', .neg evX' hneg'⟩
            | binary op x y =>
              simp only [checkExprNoFkUse, Bool.and_eq_true] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE with
              | binary evL evR hop =>
                have hszL : sizeOf x < n := by subst hesz; simp [Generic.Expr.binary.sizeOf_spec]; omega
                have hszR : sizeOf y < n := by subst hesz; simp [Generic.Expr.binary.sizeOf_spec]
                obtain ⟨hm2, hrm, _, evL'⟩ := ihS _ hszL x rfl env1 env2 h1 h2 _ _ hchk.1 hr hloc evL
                obtain ⟨h2', hr', _, evR'⟩ := ihS _ hszR y rfl env1 env2 _ hm2 h1' _ hchk.2 hrm
                  (hloc.mono evL.heap_extends) evR
                obtain ⟨hop', hor'⟩ := evalBinOp_mapAddress hop
                exact ⟨h2', hr', hor', .binary evL' evR' hop'⟩
            | construct nm targs ctor xs =>
              cases targs with
              | none => simp [checkExprNoFkUse] at hchk
              | some ts =>
                cases ts with
                | cons _ _ => simp [checkExprNoFkUse] at hchk
                | nil =>
                  simp only [checkExprNoFkUse] at hchk
                  simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map, Option.map_some,
                    List.map_nil, List.map_map] at evE ⊢
                  cases evE with
                  | construct evA =>
                    have hsz : ∀ x ∈ xs, sizeOf x < n := fun x hx => by
                      have := List.sizeOf_lt_of_mem hx; subst hesz
                      simp [Generic.Expr.construct.sizeOf_spec]; omega
                    obtain ⟨h2', hr', hovs', evA'⟩ := hList xs hsz env1 env2 h1 h2 h1' _ hchk hr hloc evA
                    change EvalArgs world [] env2 (xs.map (Generic.Expr.map Nat.cast ∘ Lower.qualifyExpr)) _ _ _ at evA'
                    have hInst : SourceSemantics.instanceName [] (qualifyName nm) (some []) = qualifyName nm := by
                      simp [SourceSemantics.instanceName, Generic.Instance.symbol]
                    have evC : EvalExpr world [] env2
                        (.construct (qualifyName nm) (some []) ctor (xs.map (Generic.Expr.map Nat.cast ∘ Lower.qualifyExpr)))
                        h2 (.construct (SourceSemantics.instanceName [] (qualifyName nm) (some [])) ctor _) h2' :=
                      SourceSemantics.EvalExpr.construct evA'
                    rw [hInst] at evC
                    exact ⟨h2', hr', (by unfold HeapOrdered.HeapOrdered; exact hovs'),
                      by simpa [Value.mapAddress] using evC⟩
            | builtin op xs =>
              simp only [checkExprNoFkUse] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map, List.map_map] at evE ⊢
              cases evE with
              | builtin evA happ =>
                have hsz : ∀ x ∈ xs, sizeOf x < n := fun x hx => by
                  have := List.sizeOf_lt_of_mem hx; subst hesz; simp [Generic.Expr.builtin.sizeOf_spec]; omega
                obtain ⟨h2', hr', hovs', evA'⟩ := hList xs hsz env1 env2 h1 h2 h1' _ hchk hr hloc evA
                obtain ⟨happ', hor'⟩ := builtin_eval_mapAddress hr' hovs' happ
                exact ⟨h2', hr', hor', .builtin evA' happ'⟩
            | letValue pat rhs rest =>
              simp only [checkExprNoFkUse, Bool.and_eq_true] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evE ⊢
              cases evE with
              | letValue evR hmat evK =>
                have hszR : sizeOf rhs < n := by subst hesz; simp [Generic.Expr.letValue.sizeOf_spec]; omega
                have hszK : sizeOf rest < n := by subst hesz; simp [Generic.Expr.letValue.sizeOf_spec]
                obtain ⟨hm2, hrm, hor, evR'⟩ := ihS _ hszR rhs rfl env1 env2 h1 h2 _ _ hchk.1.2 hr hloc evR
                obtain ⟨hmat2, hobs⟩ := matchPatternWith_mapAddress hrm world.constant world.constDepth
                  [] _ _ (some _) hor hmat
                have hnb := patNoBindFk_sound pat _ _ hchk.1.1 hmat
                have hloc2 := (hloc.mono evR.heap_extends).prepend hnb (hobs _ rfl)
                obtain ⟨h2', hr', hok, evK'⟩ := ihS _ hszK rest rfl _ _ _ hm2 h1' res hchk.2 hrm hloc2 evK
                exact ⟨h2', hr', hok, .letValue evR' hmat2 evK'⟩
            | matchValue scrut arms =>
              simp only [checkExprNoFkUse, Bool.and_eq_true] at hchk
              simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map, List.map_map] at evE ⊢
              cases evE with
              | matchValue evSc hsel evArm =>
                have hszS : sizeOf scrut < n := by subst hesz; simp [Generic.Expr.matchValue.sizeOf_spec]; omega
                obtain ⟨hm2, hrm, hos, evSc'⟩ := ihS _ hszS scrut rfl env1 env2 h1 h2 _ _ hchk.1 hr hloc evSc
                obtain ⟨pat, body, hbodyMem, hbodyEq, hbodyChk, hnb, hobs, hsel2⟩ :=
                  selectArm_replaceFk hrm hos hchk.2 (by simpa [qualifyExprF, Function.comp_def] using hsel)
                subst hbodyEq
                have hszB : sizeOf body < n := by
                  have hm1 := List.sizeOf_lt_of_mem hbodyMem
                  subst hesz
                  simp only [Generic.Expr.matchValue.sizeOf_spec, Prod.mk.sizeOf_spec] at hm1 ⊢
                  omega
                have hloc2 := (hloc.mono evSc.heap_extends).prepend hnb hobs
                obtain ⟨h2', hr', hok, evArm'⟩ := ihS _ hszB body rfl _ _ _ hm2 h1' res hbodyChk hrm hloc2 evArm
                refine ⟨h2', hr', hok, .matchValue evSc' ?_ evArm'⟩
                simpa [qualifyExprF, Function.comp_def] using hsel2
            | call callee targs args =>
              cases targs with
              | none => simp [checkExprNoFkUse] at hchk
              | some ts =>
                cases ts with
                | cons _ _ => simp [checkExprNoFkUse] at hchk
                | nil =>
                  simp only [checkExprNoFkUse] at hchk
                  simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map, Option.map_some,
                    List.map_nil, List.map_map] at evE ⊢
                  cases evE with
                  | call hltD evA evC =>
                    have hinst : SourceSemantics.instanceName [] (qualifyName callee) (some []) =
                        qualifyName callee := by
                      simp [SourceSemantics.instanceName, Generic.Instance.symbol]
                    have hszArgs : ∀ x ∈ args, sizeOf x < n := fun x hx => by
                      have := List.sizeOf_lt_of_mem hx; subst hesz
                      simp [Generic.Expr.call.sizeOf_spec]; omega
                    by_cases hmaskEmpty : (fkMaskOf fns fkTy (qualifyName callee)).isEmpty = true
                    · simp only [hmaskEmpty, ↓reduceIte] at hchk
                      obtain ⟨hm2, hrm, hovs, evA'⟩ := hList args hszArgs env1 env2 h1 h2 _ _ hchk hr hloc evA
                      obtain ⟨h2', hr', hor', evC'⟩ := evalFn_shiftGe hMap evC.toEvalFn hrm hovs
                      exact ⟨h2', hr', hor', .call evA' evC'⟩
                    · simp only [hmaskEmpty, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                        beq_iff_eq] at hchk
                      obtain ⟨hArgsLen, hCallChk⟩ := hchk
                      unfold fkMaskOf at hmaskEmpty hArgsLen hCallChk
                      cases hfindG : fns.find? (fun f => qualified f.name == qualifyName callee) with
                      | none => simp [hfindG] at hmaskEmpty
                      | some gCallee =>
                        simp only [hfindG] at hmaskEmpty hArgsLen hCallChk
                        split at hmaskEmpty
                        · next hHasFk =>
                          simp only [hHasFk, ↓reduceIte] at hArgsLen hCallChk
                          have hgMem : gCallee ∈ fns := List.mem_of_find?_eq_some hfindG
                          have hgNm : qualified gCallee.name = qualifyName callee :=
                            beq_iff_eq.mp (by simpa using List.find?_some hfindG)
                          have hCallArgs : ∀ (es : List Lower.Expr) (ps : List (String × Lower.Ty))
                              (h1a h2a h1b : Heap GLF) (vs1 : List (SourceValue GLF)),
                              (∀ x ∈ es, sizeOf x < n) →
                              es.length = ps.length →
                              checkCallArgsNoFkUse (fkMaskOf fns fkTy) fkNames es
                                (ps.map fun p => p.2 == fkTy) = true →
                              HeapShiftRel midLen Δ h1a h2a →
                              LocRelFk midLen Δ h1a fkNames wNew env1 env2 →
                              EvalArgsN world d [] env1
                                (es.map (qualifyExprF GLF)) h1a vs1 h1b →
                              ∃ (vs2 : List (SourceValue GLF)) (h2b : Heap GLF),
                                HeapShiftRel midLen Δ h1b h2b ∧
                                vs1.length = ps.length ∧
                                vs2.length = ps.length ∧
                                (∀ (i : Nat) (a1 a2 : SourceValue GLF) (p : String × Lower.Ty),
                                  vs1[i]? = some a1 → vs2[i]? = some a2 → ps[i]? = some p →
                                  (p.2 = fkTy → a2 = wNew) ∧
                                  (p.2 ≠ fkTy → HeapOrdered.HeapOrdered h1b h1b.length a1 ∧
                                    a2 = a1.mapAddress (shiftGe midLen Δ))) ∧
                                EvalArgs world [] env2 (es.map (qualifyExprF GLF)) h2a vs2 h2b := by
                            intro es
                            induction es with
                            | nil =>
                              intro ps h1a h2a h1b vs1 _ hlen _ hra _ eva
                              cases ps with
                              | cons _ _ => simp at hlen
                              | nil =>
                                cases eva
                                exact ⟨[], h2a, hra, rfl, rfl, (fun _ _ _ _ h => by cases h), SourceSemantics.EvalArgs.nil⟩
                            | cons a rest ihCA =>
                              intro ps h1a h2a h1b vs1 hszE hlen hca hra hlocA eva
                              cases ps with
                              | nil => simp at hlen
                              | cons p psRest =>
                                simp only [List.map_cons] at hca eva ⊢
                                cases eva with
                                | cons evH evT =>
                                  by_cases hpfk : p.2 = fkTy
                                  · have hpBeq : (p.2 == fkTy) = true := beq_iff_eq.mpr hpfk
                                    simp only [hpBeq, checkCallArgsNoFkUse, Bool.and_eq_true] at hca
                                    cases a with
                                    | var x =>
                                      simp only at hca
                                      have hxMem : x ∈ fkNames := List.contains_iff_mem.mp hca.1
                                      simp only [qualifyExprF, Lower.qualifyExpr, Generic.Expr.map] at evH ⊢
                                      cases evH with
                                      | var _ =>
                                        have hlk2 := (hlocA x).1 hxMem
                                        obtain ⟨vs2Rest, h2b, hrb, hl1, hl2, hrelR, evT'⟩ :=
                                          ihCA psRest h1a h2a h1b _
                                            (fun z hz => hszE z (List.mem_cons_of_mem _ hz))
                                            (Nat.succ.inj hlen) hca.2 hra hlocA evT
                                        refine ⟨wNew :: vs2Rest, h2b, hrb, by simp [hl1], by simp [hl2],
                                          fun i a1 a2 q ha1 ha2 hq => ?_, .cons (.var hlk2) evT'⟩
                                        cases i with
                                        | zero =>
                                          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha1 ha2 hq
                                          subst ha1; subst ha2; subst hq
                                          exact ⟨fun _ => rfl, fun hne => absurd hpfk hne⟩
                                        | succ i' =>
                                          simp only [List.getElem?_cons_succ] at ha1 ha2 hq
                                          exact hrelR i' a1 a2 q ha1 ha2 hq
                                    | literal _ | tuple _ | array _ | «repeat» _ _ | index _ _
                                    | slice _ _ _ | project _ _ | store _ | load _ | hint _ _ _
                                    | neg _ | binary _ _ _ | construct _ _ _ _ | builtin _ _
                                    | letValue _ _ _ | matchValue _ _ | call _ _ _ | control _ _
                                    | global _ _ | update _ _ | record _ _ | member _ _
                                    | constructAs _ _ _ _ => simp at hca
                                  · have hpBeq : (p.2 == fkTy) = false := beq_false_of_ne hpfk
                                    simp only [hpBeq, checkCallArgsNoFkUse, Bool.and_eq_true] at hca
                                    obtain ⟨hm2a, hrma, hoha, evH'⟩ :=
                                      ihS (sizeOf a) (hszE a List.mem_cons_self) a rfl env1 env2
                                        h1a h2a _ _ hca.1 hra hlocA evH
                                    obtain ⟨vs2Rest, h2b, hrb, hl1, hl2, hrelR, evT'⟩ :=
                                      ihCA psRest _ hm2a h1b _
                                        (fun z hz => hszE z (List.mem_cons_of_mem _ hz))
                                        (Nat.succ.inj hlen) hca.2 hrma
                                        (hlocA.mono evH.heap_extends) evT
                                    refine ⟨_ :: vs2Rest, h2b, hrb, by simp [hl1], by simp [hl2],
                                      fun i a1 a2 q ha1 ha2 hq => ?_, .cons evH' evT'⟩
                                    cases i with
                                    | zero =>
                                      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha1 ha2 hq
                                      subst ha1; subst ha2; subst hq
                                      exact ⟨fun heq => absurd heq hpfk,
                                        fun _ => ⟨heapOrdered_extends evT.heap_extends hoha, rfl⟩⟩
                                    | succ i' =>
                                      simp only [List.getElem?_cons_succ] at ha1 ha2 hq
                                      exact hrelR i' a1 a2 q ha1 ha2 hq
                          obtain ⟨vs2, hm2, hrm, hl1, hl2, hrelArgs, evA'⟩ :=
                            hCallArgs args gCallee.params h1 h2 _ _ hszArgs
                              (by simpa using hArgsLen) hCallChk hr hloc evA
                          rw [← hgNm] at evC
                          obtain ⟨h2', hr', hor', evC'⟩ :=
                            ihD _ hltD gCallee hgMem _ vs2 _ hm2 h1' res hrm hl1 hl2 hrelArgs evC
                          rw [hgNm, ← hinst] at evC'
                          change EvalArgs world [] env2 (args.map fun x => Generic.Expr.map Nat.cast (Lower.qualifyExpr x)) _ _ _ at evA'
                          exact ⟨h2', hr', hor', SourceSemantics.EvalExpr.call evA' evC'⟩
                        · simp at hmaskEmpty
            | control _ _ | global _ _ | update _ _ | record _ _ | member _ _ | constructAs _ _ _ _ =>
              simp [checkExprNoFkUse] at hchk
        exact hBySize (sizeOf e) e rfl
      intro f hf as1 as2 h1 h2 h1' res hr hlen1' hlen2' hrelA evFnN
      obtain ⟨⟨hndP, hplain⟩, hchkBody⟩ := hAllFns f hf
      have hplainQ : Lower.isPlainExpr (qualifyExprF GLF f.body) = true := by
        rw [Lower.isPlainExpr_qualifyExprF]; exact hplain
      have hwh := hHasFns f hf
      obtain ⟨_, evBody⟩ := Backward.evalFnN_plain_inv hwh hplainQ evFnN
      have hprep1 : world.prepare (qualified f.name) as1 =
          .ok ([], (f.params.map Prod.fst).zip as1, qualifyExprF GLF f.body) := by
        cases evFnN with
        | intro hp _ => obtain ⟨rfl, _, rfl, rfl⟩ := hwh as1 _ _ _ hp; exact hp
        | returned hp _ => obtain ⟨rfl, _, rfl, rfl⟩ := hwh as1 _ _ _ hp; exact hp
      have hprep2 : world.prepare (qualified f.name) as2 =
          .ok ([], (f.params.map Prod.fst).zip as2, qualifyExprF GLF f.body) :=
        hPrep f hf as1 as2 hprep1 (hlen2'.trans hlen1'.symm) fun i a1 a2 p ha1 ha2 hgp =>
          ⟨(hrelA i a1 a2 p ha1 ha2 hgp).1, fun hne => ⟨shiftGe midLen Δ, ((hrelA i a1 a2 p ha1 ha2 hgp).2 hne).2⟩⟩
      have hloc0 := locRelFk_of_zip hndP hlen1' hlen2' hrelA
      obtain ⟨h2', hr', hor', evBody'⟩ := hExpr (fkParamNames fkTy f) f.body
        ((f.params.map Prod.fst).zip as1) ((f.params.map Prod.fst).zip as2) h1 h2 h1' res
        hchkBody hr hloc0 evBody
      exact ⟨h2', hr', hor', .intro hprep2 evBody'⟩
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact hMain d g hg args1 args2 mid (mid ++ boxCells) h1' r
    (HeapShiftRel.init mid boxCells) hlen1 hlen2 hargsRel evN

/-! ### Heap allocation and `BTVR` / `ValOk` witness for `encodeFirFixedKeyBox` -/

private def u32WordVal (n : Nat) : SourceValue GLF :=
  .tuple [
    .field ((n % 256 : Nat) : GLF),
    .field (((n / 256) % 256 : Nat) : GLF),
    .field (((n / 65536) % 256 : Nat) : GLF),
    .field (((n / 16777216) % 256 : Nat) : GLF)
  ]

private def u64WordVal (n : Nat) : SourceValue GLF :=
  .tuple [
    .field ((n % 256 : Nat) : GLF),
    .field (((n / 256) % 256 : Nat) : GLF),
    .field (((n / 65536) % 256 : Nat) : GLF),
    .field (((n / 16777216) % 256 : Nat) : GLF),
    .field (((n / 4294967296) % 256 : Nat) : GLF),
    .field (((n / 1099511627776) % 256 : Nat) : GLF),
    .field (((n / 281474976710656) % 256 : Nat) : GLF),
    .field (((n / 72057594037927936) % 256 : Nat) : GLF)
  ]

private theorem isU32Val_u32WordVal {n : Nat} (hn : n < 2 ^ 32) :
    TypedGadgets.isU32Val (F := GLF) n (u32WordVal n) := by
  refine ⟨n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256,
    by omega, by omega, by omega, by omega, ?_, rfl⟩
  unfold Aiur.Library.U32.pack
  omega

private theorem isU64Val_u64WordVal {n : Nat} (hn : n < 2 ^ 64) :
    Gadgets.isU64Val (F := GLF) n (u64WordVal n) := by
  refine ⟨n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256,
    (n / 4294967296) % 256, (n / 1099511627776) % 256, (n / 281474976710656) % 256,
    (n / 72057594037927936) % 256,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, rfl⟩
  unfold Aiur.Library.U64.pack
  omega

private theorem alloc_repLimbsC_u64 (h : Heap GLF) {n : Nat} (hn : n < 2 ^ 64) :
    ∃ (cells : Heap GLF) (p : SourceValue GLF),
      RepLimbsC (h ++ cells) n p := by
  by_cases hz : n = 0
  · subst hz
    refine ⟨[.construct KernelPrimSpec.limbListEnum "Nil" []],
      .ptr (.enum KernelPrimSpec.limbListEnum) h.length,
      [], Aiur.RepLinkedList.nil (by simp), rfl, KernelPrimSpec.canonLimbs_nil⟩
  · let cNil : SourceValue GLF := .construct KernelPrimSpec.limbListEnum "Nil" []
    let cCons : SourceValue GLF :=
      .construct KernelPrimSpec.limbListEnum "Cons"
        [u64WordVal n, .ptr (.enum KernelPrimSpec.limbListEnum) h.length]
    let w : UInt64 := UInt64.ofNat n
    have hwNat : w.toNat = n := by
      change (UInt64.ofNat n).toNat = n
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
    have hAtNil : (h ++ [cNil, cCons])[h.length]? = some cNil := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    have hAtCons : (h ++ [cNil, cCons])[h.length + 1]? = some cCons := by
      rw [List.getElem?_append_right (by omega)]; simp
    have hU64 : Aiur.Library.RepU64 (h ++ [cNil, cCons]) w (u64WordVal n) :=
      (KernelPrimSpec.repU64_iff_isU64Val _ w _).mpr (by rw [hwNat]; exact isU64Val_u64WordVal hn)
    refine ⟨[cNil, cCons], .ptr (.enum KernelPrimSpec.limbListEnum) (h.length + 1),
      [w], Aiur.RepLinkedList.cons hAtCons hU64 (Aiur.RepLinkedList.nil hAtNil), ?_, ?_⟩
    · simp [KernelPrimSpec.limbsVal_cons, KernelPrimSpec.limbsVal_nil, hwNat]
    · exact KernelPrimSpec.canonLimbs_cons.mpr ⟨fun _ h0 => hz (by
        have := congrArg UInt64.toNat h0; rw [hwNat] at this; exact this),
        KernelPrimSpec.canonLimbs_nil⟩

/-- Decidable check that natural `n < 2^64` can be allocated into BigNat representation `r`. -/
def natFitsBigRep (r : BigRep) (n : Nat) : Bool :=
  decide (n < 2 ^ 64) &&
  match r with
  | .bigNat => true
  | .base (.nat b) => decide (n < min b natLimit)
  | .base .w8 => decide (n < 256)
  | .base .w16 => decide (n < 65536)
  | .base .w32 => decide (n < 2 ^ 32)
  | .base .w64 => true
  | .base .obj => true
  | _ => false

/-- Check that shape `sh` accepts literal `.lit (.nat n)` under `IxCC.Fir.Shape.ValOk`. -/
def shapeAcceptsNatVal (sh : Shape) (n : Nat) : Bool :=
  match sh with
  | .nat | .any => true
  | .natLt b => decide (n < b)
  | .word w => decide (n < w.size)
  | _ => false

private theorem valOk_nat_of_shapeAcceptsNatVal {cert : ShapeCert} {sh : Shape} {n : Nat}
    (h : shapeAcceptsNatVal sh n = true) :
    IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc sh (.lit (.nat n)) := by
  cases sh with
  | nat => exact .nat n
  | any => exact .any _
  | natLt b => exact .natLt (decide_eq_true_eq.mp h)
  | word w => exact .word (decide_eq_true_eq.mp h)
  | _ => cases h

private theorem allocNat_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : Heap GLF) {r : BigRep} {n : Nat} (hfit : natFitsBigRep r n = true) :
    ∃ (cells : Heap GLF) (w : SourceValue GLF),
      BTVR P cert plan (bigFast P cert) (h ++ cells) r (.lit (.nat n)) w := by
  unfold natFitsBigRep at hfit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
  obtain ⟨hn64, hrep⟩ := hfit
  cases r with
  | bigNat =>
    obtain ⟨cells, p, hp⟩ := alloc_repLimbsC_u64 h hn64
    exact ⟨cells, p, BTVR.bigNat hp.toRepLimbs⟩
  | base br =>
    cases br with
    | nat b =>
      exact ⟨[], .field (n : GLF), by simpa using BTVR.nat (decide_eq_true_eq.mp hrep)⟩
    | w8 =>
      exact ⟨[], .field (n : GLF), by simpa using BTVR.w8 (decide_eq_true_eq.mp hrep)⟩
    | w16 =>
      exact ⟨[], .field (n : GLF), by simpa using BTVR.w16 (decide_eq_true_eq.mp hrep)⟩
    | w32 =>
      exact ⟨[], u32WordVal n,
        by simpa using BTVR.w32 (isU32Val_u32WordVal (decide_eq_true_eq.mp hrep))⟩
    | w64 =>
      exact ⟨[], u64WordVal n,
        by simpa using BTVR.w64 (isU64Val_u64WordVal hn64)⟩
    | obj =>
      by_cases hsm : n < natLimit
      · exact ⟨[], .construct Lower.objQName "N" [.field (n : GLF)],
          by simpa using BTVR.obj (BigNatWholeProof.BVR.nat hsm)⟩
      · obtain ⟨cells, p, hp⟩ := alloc_repLimbsC_u64 h hn64
        exact ⟨cells, .construct Lower.objQName "BN" [p],
          BTVR.obj (BigNatWholeProof.BVR.natBig hp.toRepLimbs)⟩
    | irr | «enum» _ | data _ => cases hrep

mutual
/-- Structural certificate that a concrete FIR value `v` is both `ValOk` at `sh` and heap-allocatable
into a `BTVR`-related `SourceValue GLF` at representation `r`. -/
inductive FirValAllocOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) :
    Shape → BigRep → Val → Prop where
  | nat {sh : Shape} {r : BigRep} {n : Nat}
      (hsh : shapeAcceptsNatVal sh n = true)
      (hfit : natFitsBigRep r n = true) :
      FirValAllocOk P cert plan sh r (.lit (.nat n))
  | data {d ci idx : Nat} {D : DataDecl CtorKey} {c : CtorInfo}
      {fl : List Shape} {entry : IxCC.Lam.CtorInfo} {fs : List Val}
      (hdata : cert.data? d = some D)
      (hctor : D.ctors[ci]? = some (c.key, fl))
      (atIdx : P.ctors[idx]? = some entry)
      (keyEq : entry.key = c.key)
      (arityEq : fs.length = entry.arity)
      (flLen : fl.length = entry.arity)
      (fields : FirFieldsAllocOk P cert plan d ci 0 fl fs) :
      FirValAllocOk P cert plan (.data d) (.base (.data d)) (.ctor c fs)

inductive FirFieldsAllocOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) :
    Nat → Nat → Nat → List Shape → List Val → Prop where
  | nil {owner ci fi : Nat} : FirFieldsAllocOk P cert plan owner ci fi [] []
  | cons {owner ci fi : Nat} {sh : Shape} {fl : List Shape} {v : Val} {vs : List Val}
      (hd : FirValAllocOk P cert plan sh (bigDataFieldRep plan (bigFast P cert) owner ci fi sh) v)
      (tl : FirFieldsAllocOk P cert plan owner ci (fi + 1) fl vs) :
      FirFieldsAllocOk P cert plan owner ci fi (sh :: fl) (v :: vs)
end

mutual
private theorem FirValAllocOk.valOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {sh : Shape} {r : BigRep} {v : Val} (h : FirValAllocOk P cert plan sh r v) :
    IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc sh v := by
  cases h with
  | nat hsh _ => exact valOk_nat_of_shapeAcceptsNatVal hsh
  | data hdata hctor _ _ _ _ hfs =>
    exact .data hdata (List.mem_of_getElem? hctor) (FirFieldsAllocOk.valsOk hfs)

private theorem FirFieldsAllocOk.valsOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {owner ci fi : Nat} {fl : List Shape} {fs : List Val}
    (h : FirFieldsAllocOk P cert plan owner ci fi fl fs) :
    ValsOk cert TypedBackward.dummyEnc fl fs := by
  cases h with
  | nil => exact .nil
  | cons hd tl => exact .cons (FirValAllocOk.valOk hd) (FirFieldsAllocOk.valsOk tl)
end

mutual
private theorem FirValAllocOk.alloc {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {sh : Shape} {r : BigRep} {v : Val} (h : FirValAllocOk P cert plan sh r v)
    (heap : Heap GLF) :
    ∃ (cells : Heap GLF) (w : SourceValue GLF),
      BTVR P cert plan (bigFast P cert) (heap ++ cells) r v w ∧
      (∀ d, r = .base (.data d) →
        ((bigFast P cert).isPtrData d = true → ∃ a, w = .ptr (.enum (dataQName d)) a) ∧
        ((bigFast P cert).isPtrData d = false → w.type = .enum (dataQName d))) := by
  cases h with
  | nat _ hfit =>
    obtain ⟨cells, w, hbtvr⟩ := allocNat_btvr (P := P) (cert := cert) (plan := plan) heap hfit
    refine ⟨cells, w, hbtvr, fun d hr => ?_⟩
    rw [hr] at hfit
    simp [natFitsBigRep] at hfit
  | @data d ci idx D c fl entry fs hdata hctor atIdx keyEq arityEq flLen hfs =>
    obtain ⟨cellsF, ws, hfields⟩ := FirFieldsAllocOk.alloc hfs heap
    let wCtor : SourceValue GLF := .construct (dataQName d) (ctorNameOf idx c.key) ws
    cases hptr : (bigFast P cert).isPtrData d with
    | false =>
      refine ⟨cellsF, wCtor,
        BTVR.dataVal hptr hdata hctor atIdx keyEq arityEq flLen hfields, fun d' hd' => ?_⟩
      simp only [BigRep.base.injEq, TypedRep.Rep.data.injEq] at hd'
      subst hd'
      exact ⟨(fun ht => by rw [hptr] at ht; cases ht), fun _ => by simp [wCtor, Value.type]⟩
    | true =>
      have hAt : (heap ++ (cellsF ++ [wCtor]))[(heap ++ cellsF).length]? = some wCtor := by
        rw [← List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have ext : Heap.Extends (heap ++ cellsF) (heap ++ (cellsF ++ [wCtor])) := by
        rw [← List.append_assoc]
        exact ⟨[wCtor], rfl⟩
      refine ⟨cellsF ++ [wCtor], .ptr (.enum (dataQName d)) (heap ++ cellsF).length,
        BTVR.dataPtrVal hptr hAt hdata hctor atIdx keyEq arityEq flLen (hfields.extend ext),
        fun d' hd' => ?_⟩
      simp only [BigRep.base.injEq, TypedRep.Rep.data.injEq] at hd'
      subst hd'
      exact ⟨fun _ => ⟨_, rfl⟩, fun hf => by rw [hptr] at hf; cases hf⟩

private theorem FirFieldsAllocOk.alloc {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {owner ci fi : Nat} {fl : List Shape} {fs : List Val}
    (h : FirFieldsAllocOk P cert plan owner ci fi fl fs)
    (heap : Heap GLF) :
    ∃ (cells : Heap GLF) (ws : List (SourceValue GLF)),
      BTVRDataFields P cert plan (bigFast P cert) (heap ++ cells) owner ci fi fl fs ws := by
  cases h with
  | nil => exact ⟨[], [], by simpa using BTVRDataFields.nil⟩
  | @cons owner ci fi sh fl' v vs hd tl =>
    obtain ⟨cells1, w1, hbtvr1, _⟩ := FirValAllocOk.alloc hd heap
    cases hnp : bigDataFieldNeedsPtr (bigFast P cert) owner
        (bigDataFieldRep plan (bigFast P cert) owner ci fi sh) with
    | false =>
      obtain ⟨cells2, ws2, hfields2⟩ := FirFieldsAllocOk.alloc tl (heap ++ cells1)
      have ext2 : Heap.Extends (heap ++ cells1) (heap ++ (cells1 ++ cells2)) := by
        rw [← List.append_assoc]; exact ⟨cells2, rfl⟩
      rw [List.append_assoc] at hfields2
      exact ⟨cells1 ++ cells2, w1 :: ws2,
        .consInline hnp (hbtvr1.extend ext2) hfields2⟩
    | true =>
      let addr1 := (heap ++ cells1).length
      obtain ⟨cells2, ws2, hfields2⟩ := FirFieldsAllocOk.alloc tl (heap ++ (cells1 ++ [w1]))
      have ext1 : Heap.Extends (heap ++ cells1) (heap ++ (cells1 ++ [w1] ++ cells2)) := by
        rw [← List.append_assoc]; exact ⟨[w1] ++ cells2, by simp [List.append_assoc]⟩
      have hAt1 : (heap ++ (cells1 ++ [w1] ++ cells2))[addr1]? = some w1 := by
        have : heap ++ (cells1 ++ [w1] ++ cells2) = (heap ++ cells1) ++ (w1 :: cells2) := by
          simp [List.append_assoc]
        rw [this, List.getElem?_append_right (Nat.le_refl _)]
        simp [addr1]
      have hfields2' : BTVRDataFields P cert plan (bigFast P cert)
          (heap ++ (cells1 ++ [w1] ++ cells2)) owner ci (fi + 1) fl' vs ws2 := by
        simpa [List.append_assoc] using hfields2
      exact ⟨cells1 ++ [w1] ++ cells2, .ptr w1.type addr1 :: ws2,
        .consPtr hnp hAt1 (hbtvr1.extend ext1) hfields2'⟩
end

/-- Complete shape/constructor schema for allocating `encodeFirFixedKeyBox` into `BTVR`/`ValOk`. -/
structure FixedKeySchema where
  layout : FixedKeyCtorLayout
  dData : Nat
  dNatList : Nat
  dNodeList : Nat
  dNode : Nat
  dLkList : Nat
  dLkRow : Nat
  dCircList : Nat
  dCircRow : Nat
  dU64List : Nat
  dU64Bytes : Nat
  fkNilIdx : Nat × Nat
  fkBoxIdx : Nat × Nat
  fkDataIdx : Nat × Nat
  natNilIdx : Nat × Nat
  natConsIdx : Nat × Nat
  nodeNilIdx : Nat × Nat
  nodeConsIdx : Nat × Nat
  nodeCtorIdxs : List (Nat × Nat)
  lkNilIdx : Nat × Nat
  lkConsIdx : Nat × Nat
  lkRowIdx : Nat × Nat
  circNilIdx : Nat × Nat
  circConsIdx : Nat × Nat
  circRowIdx : Nat × Nat
  u64NilIdx : Nat × Nat
  u64ConsIdx : Nat × Nat
  u64BytesIdx : Nat × Nat

/-- Check that `(ci, idx)` in `cert.data? d` and `P.ctors` matches constructor `c` with field
shapes `fl`. -/
def checkCtorRow (P : Program) (cert : ShapeCert) (d : Nat) (ciIdx : Nat × Nat)
    (c : CtorInfo) : Option (List Shape) :=
  match cert.data? d, P.ctors[ciIdx.2]? with
  | some D, some entry =>
    match D.ctors[ciIdx.1]? with
    | some (ck, fl) =>
      if ck == c.key && entry.key == c.key && fl.length == entry.arity then some fl else none
    | none => none
  | _, _ => none

private theorem checkCtorRow_spec {P : Program} {cert : ShapeCert} {d : Nat}
    {ciIdx : Nat × Nat} {c : CtorInfo} {fl : List Shape}
    (h : checkCtorRow P cert d ciIdx c = some fl) :
    ∃ D entry,
      cert.data? d = some D ∧
      D.ctors[ciIdx.1]? = some (c.key, fl) ∧
      P.ctors[ciIdx.2]? = some entry ∧
      entry.key = c.key ∧
      fl.length = entry.arity := by
  unfold checkCtorRow at h
  cases hd : cert.data? d with
  | none => simp [hd] at h
  | some D =>
  cases hp : P.ctors[ciIdx.2]? with
  | none => simp [hd, hp] at h
  | some entry =>
  simp only [hd, hp] at h
  cases hdc : D.ctors[ciIdx.1]? with
  | none => simp [hdc] at h
  | some pair =>
    rcases pair with ⟨ck, fl'⟩
    simp only [hdc] at h
    split at h
    · next hcond =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨D, entry, rfl, hcond.1.1 ▸ hdc, rfl, hcond.1.2, hcond.2⟩
    · cases h

private def checkListSchema (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dList : Nat) (nilIdx consIdx : Nat × Nat) (cNil cCons : CtorInfo)
    (elemSh : Shape) : Option BigRep :=
  let fast := bigFast P cert
  match checkCtorRow P cert dList nilIdx cNil, checkCtorRow P cert dList consIdx cCons with
  | some [], some [sh0, sh1] =>
    if sh0 == elemSh && sh1 == .data dList &&
       bigDataFieldRep plan fast dList consIdx.1 1 (.data dList) == .base (.data dList) then
      some (bigDataFieldRep plan fast dList consIdx.1 0 elemSh)
    else none
  | _, _ => none

private theorem encodeFirList_allocOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dList : Nat} {nilIdx consIdx : Nat × Nat} {cNil cCons : CtorInfo}
    {elemSh : Shape} {elemR : BigRep}
    (hList : checkListSchema P cert plan dList nilIdx consIdx cNil cCons elemSh = some elemR) :
    ∀ (elems : List Val),
      (∀ v ∈ elems, FirValAllocOk P cert plan elemSh elemR v) →
      FirValAllocOk P cert plan (.data dList) (.base (.data dList)) (encodeFirList cNil cCons elems) := by
  unfold checkListSchema at hList
  cases hnil : checkCtorRow P cert dList nilIdx cNil with
  | none => simp [hnil] at hList
  | some flNil =>
  cases flNil with
  | cons _ _ => simp [hnil] at hList
  | nil =>
  cases hcons : checkCtorRow P cert dList consIdx cCons with
  | none => simp [hnil, hcons] at hList
  | some flCons =>
  cases flCons with
  | nil => simp [hnil, hcons] at hList
  | cons sh0 r0 =>
  cases r0 with
  | nil => simp [hnil, hcons] at hList
  | cons sh1 r1 =>
  cases r1 with
  | cons _ _ => simp [hnil, hcons] at hList
  | nil =>
    simp only [hnil, hcons] at hList
    split at hList
    · next hcond =>
      simp only [Option.some.injEq] at hList
      subst hList
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨rfl, rfl⟩, htlRep⟩ := hcond
      obtain ⟨Dn, en, hdn, hcn, hpn, hkn, harn⟩ := checkCtorRow_spec hnil
      obtain ⟨Dc, ec, hdc, hcc, hpc, hkc, harc⟩ := checkCtorRow_spec hcons
      intro elems helems
      induction elems with
      | nil =>
        exact FirValAllocOk.data hdn hcn hpn hkn (by simpa using harn) harn .nil
      | cons x xs ih =>
        have hx := helems x List.mem_cons_self
        have hxs := ih fun y hy => helems y (List.mem_cons_of_mem _ hy)
        exact FirValAllocOk.data hdc hcc hpc hkc (by simpa using harc) harc
          (.cons hx (.cons (htlRep ▸ hxs) .nil))
    · cases hList

private def checkNatFieldsRow (plan : BigNatPlan) (fast : BigNatLower.FastRepEnv)
    (d ci : Nat) (fl : List Shape) (vals : List Nat) : Bool :=
  (fl.length == vals.length) &&
  (List.range fl.length).all fun j =>
    match fl[j]?, vals[j]? with
    | some sh, some v => shapeAcceptsNatVal sh v && natFitsBigRep (bigDataFieldRep plan fast d ci j sh) v
    | _, _ => false

private theorem natFields_allocOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {d ci : Nat} :
    ∀ (fi : Nat) (fl : List Shape) (vals : List Nat),
      fl.length = vals.length →
      (∀ (j : Nat) (sh : Shape) (v : Nat), fl[j]? = some sh → vals[j]? = some v →
        shapeAcceptsNatVal sh v = true ∧
        natFitsBigRep (bigDataFieldRep plan (bigFast P cert) d ci (fi + j) sh) v = true) →
      FirFieldsAllocOk P cert plan d ci fi fl (vals.map fun v => .lit (.nat v))
  | _, [], [], _, _ => .nil
  | _, [], _ :: _, hlen, _ | _, _ :: _, [], hlen, _ => by cases hlen
  | fi, sh :: fl, v :: vals, hlen, hall => by
    have h0 := hall 0 sh v rfl rfl
    rw [Nat.add_zero] at h0
    refine .cons (.nat h0.1 h0.2) (natFields_allocOk (fi + 1) fl vals (Nat.succ.inj hlen) ?_)
    intro j sh' v' hsh' hv'
    have h1 := hall (j + 1) sh' v' (by simpa using hsh') (by simpa using hv')
    have hadd : fi + (j + 1) = fi + 1 + j := by omega
    simpa [hadd] using h1

private theorem natFields_allocOk_of_check {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {d ci : Nat} {fl : List Shape} {vals : List Nat}
    (h : checkNatFieldsRow plan (bigFast P cert) d ci fl vals = true) :
    fl.length = vals.length ∧
    FirFieldsAllocOk P cert plan d ci 0 fl (vals.map fun v => .lit (.nat v)) := by
  unfold checkNatFieldsRow at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, natFields_allocOk 0 fl vals h.1 fun j sh v hsh hv => ?_⟩
  have hj : j < fl.length := (List.getElem?_eq_some_iff.mp hsh).1
  have hjOk := h.2 j (List.mem_range.mpr hj)
  simp only [hsh, hv, Bool.and_eq_true] at hjOk
  simpa using hjOk

private def checkRowStructSchema (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dRow : Nat) (rowIdx : Nat × Nat) (cRow : CtorInfo) (rows : List (List Nat)) : Bool :=
  let fast := bigFast P cert
  match checkCtorRow P cert dRow rowIdx cRow with
  | none => false
  | some fl => rows.all (checkNatFieldsRow plan fast dRow rowIdx.1 fl)

private theorem encodeFirRowStruct_allocOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dRow : Nat} {rowIdx : Nat × Nat} {cRow : CtorInfo} {rows : List (List Nat)}
    (h : checkRowStructSchema P cert plan dRow rowIdx cRow rows = true)
    {row : List Nat} (hmem : row ∈ rows) :
    FirValAllocOk P cert plan (.data dRow) (.base (.data dRow)) (encodeFirRowStruct cRow row) := by
  unfold checkRowStructSchema at h
  cases hcr : checkCtorRow P cert dRow rowIdx cRow with
  | none => simp [hcr] at h
  | some fl =>
    simp only [hcr, List.all_eq_true] at h
    obtain ⟨D, entry, hd, hc, hp, hk, har⟩ := checkCtorRow_spec hcr
    obtain ⟨hlen, hfs⟩ := natFields_allocOk_of_check (h row hmem)
    exact FirValAllocOk.data hd hc hp hk (by simp [← hlen, har]) har hfs

private def checkNodeSchema (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dNode : Nat) (nodeIdxs : List (Nat × Nat)) (cNodes : List CtorInfo)
    (nodes : List (List Nat)) : Bool :=
  let fast := bigFast P cert
  let rowInfo : List (Option (Nat × Nat × List Shape)) :=
    (List.range 10).map fun tag =>
      match sysNodeCtorArity tag, nodeIdxs[tag]?, cNodes[tag]? with
      | some arity, some ciIdx, some cNode =>
        (checkCtorRow P cert dNode ciIdx cNode).map fun fl => (arity, ciIdx.1, fl)
      | _, _, _ => none
  (nodeIdxs.length == 10) && (cNodes.length == 10) &&
  nodes.all fun row =>
    let tag := row.getD 0 10
    match rowInfo[tag]?.join with
    | some (arity, ci, fl) => checkNatFieldsRow plan fast dNode ci fl ((row.drop 1).take arity)
    | none => false

private theorem encodeFirSysNode_allocOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dNode : Nat} {nodeIdxs : List (Nat × Nat)} {cNodes : List CtorInfo}
    {nodes : List (List Nat)}
    (h : checkNodeSchema P cert plan dNode nodeIdxs cNodes nodes = true)
    {row : List Nat} (hmem : row ∈ nodes) :
    FirValAllocOk P cert plan (.data dNode) (.base (.data dNode)) (encodeFirSysNode cNodes row) := by
  unfold checkNodeSchema at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hrow := h.2 row hmem
  cases hrow0 : row with
  | nil =>
    rw [hrow0] at hrow
    simp [List.getD] at hrow
  | cons tag rest =>
    rw [hrow0] at hrow
    by_cases hlt : tag < 10
    · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, List.getElem?_map,
        List.getElem?_range, hlt, ↓reduceIte, Option.map_some, Option.join_some] at hrow
      cases har : sysNodeCtorArity tag with
      | none => simp [har] at hrow
      | some arity =>
      cases hni : nodeIdxs[tag]? with
      | none => simp [har, hni] at hrow
      | some ciIdx =>
      cases hcn : cNodes[tag]? with
      | none => simp [har, hni, hcn] at hrow
      | some cNode =>
      simp only [har, hni, hcn] at hrow
      cases hcr : checkCtorRow P cert dNode ciIdx cNode with
      | none => simp [hcr] at hrow
      | some fl =>
        simp only [hcr, Option.map_some] at hrow
        obtain ⟨D, entry, hd, hc, hp, hk, hflen⟩ := checkCtorRow_spec hcr
        obtain ⟨hlen, hfs⟩ := natFields_allocOk_of_check hrow
        have hEnc : encodeFirSysNode cNodes (tag :: rest) =
            .ctor cNode ((((tag :: rest).drop 1).take arity).map fun v => .lit (.nat v)) := by
          simp [encodeFirSysNode, List.getD, har, hcn]
        rw [hEnc]
        exact FirValAllocOk.data hd hc hp hk (by rw [List.length_map, ← hlen, hflen]) hflen hfs
    · simp [List.getD, hlt] at hrow

/-- Decidable whole-schema check certifying that `encodeFirFixedKeyBox S.layout tbl` is both
`ValOk` and `BTVR`-allocatable on any heap `mid`. -/
def checkFixedKeySchema (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (S : FixedKeySchema) (tbl : FlatFixedTables) : Bool :=
  let L := S.layout
  let fast := bigFast P cert
  let natListOk :=
    match checkCtorRow P cert S.dNatList S.natConsIdx L.cNatCons with
    | some (sh0 :: _) =>
      match checkListSchema P cert plan S.dNatList S.natNilIdx S.natConsIdx
          L.cNatNil L.cNatCons sh0 with
      | some elemR =>
        tbl.metaVals.all (fun v => shapeAcceptsNatVal sh0 v && natFitsBigRep elemR v) &&
        tbl.ids.all (fun v => shapeAcceptsNatVal sh0 v && natFitsBigRep elemR v) &&
        tbl.weights.all (fun v => shapeAcceptsNatVal sh0 v && natFitsBigRep elemR v) &&
        tbl.romWidths.all (fun v => shapeAcceptsNatVal sh0 v && natFitsBigRep elemR v)
      | none => false
    | _ => false
  let nodeListOk :=
    checkListSchema P cert plan S.dNodeList S.nodeNilIdx S.nodeConsIdx L.cNodeNil L.cNodeCons
      (.data S.dNode) == some (.base (.data S.dNode)) &&
    checkNodeSchema P cert plan S.dNode S.nodeCtorIdxs L.cNodes tbl.nodes
  let lkListOk :=
    checkListSchema P cert plan S.dLkList S.lkNilIdx S.lkConsIdx L.cLkNil L.cLkCons
      (.data S.dLkRow) == some (.base (.data S.dLkRow)) &&
    checkRowStructSchema P cert plan S.dLkRow S.lkRowIdx L.cLkRow tbl.lookups
  let circListOk :=
    checkListSchema P cert plan S.dCircList S.circNilIdx S.circConsIdx L.cCircNil L.cCircCons
      (.data S.dCircRow) == some (.base (.data S.dCircRow)) &&
    checkRowStructSchema P cert plan S.dCircRow S.circRowIdx L.cCircRow tbl.circuits
  let u64ListOk :=
    checkListSchema P cert plan S.dU64List S.u64NilIdx S.u64ConsIdx L.cU64Nil L.cU64Cons
      (.data S.dU64Bytes) == some (.base (.data S.dU64Bytes)) &&
    checkRowStructSchema P cert plan S.dU64Bytes S.u64BytesIdx L.cU64Bytes tbl.tlimbs &&
    checkRowStructSchema P cert plan S.dU64Bytes S.u64BytesIdx L.cU64Bytes tbl.prepCap
  let expectedDataFields : List Shape :=
    [.data S.dNatList, .data S.dNodeList, .data S.dNatList, .data S.dLkList,
     .data S.dCircList, .data S.dU64List, .data S.dU64List, .data S.dNatList, .data S.dNatList]
  let dataOk :=
    match checkCtorRow P cert S.dData S.fkDataIdx L.cFkData with
    | some fl =>
      (fl == expectedDataFields) &&
      (List.range 9).all fun j =>
        match expectedDataFields[j]? with
        | some (.data dj) => bigDataFieldRep plan fast S.dData S.fkDataIdx.1 j (.data dj) == .base (.data dj)
        | _ => false
    | none => false
  let boxOk :=
    (checkCtorRow P cert L.dFk S.fkNilIdx L.cFkNil == some []) &&
    if L.boxHasRest then
      (checkCtorRow P cert L.dFk S.fkBoxIdx L.cFkBox == some [.data S.dData, .data L.dFk]) &&
      (bigDataFieldRep plan fast L.dFk S.fkBoxIdx.1 0 (.data S.dData) == .base (.data S.dData)) &&
      (bigDataFieldRep plan fast L.dFk S.fkBoxIdx.1 1 (.data L.dFk) == .base (.data L.dFk))
    else
      (checkCtorRow P cert L.dFk S.fkBoxIdx L.cFkBox == some [.data S.dData]) &&
      (bigDataFieldRep plan fast L.dFk S.fkBoxIdx.1 0 (.data S.dData) == .base (.data S.dData))
  natListOk && nodeListOk && lkListOk && circListOk && u64ListOk && dataOk && boxOk

/-- Soundness of `checkFixedKeySchema`: produces `ValOk` and heap-allocated `BTVR` for
`encodeFirFixedKeyBox S.layout tbl` on any heap `mid`. -/
theorem allocFirFixedKeyBox_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {S : FixedKeySchema} {tbl : FlatFixedTables}
    (hSchema : checkFixedKeySchema P cert plan S tbl = true) (mid : Heap GLF) :
    IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc (.data S.layout.dFk)
      (encodeFirFixedKeyBox S.layout tbl) ∧
    ∃ (boxCells : Heap GLF) (wFkBox : SourceValue GLF),
      BTVR P cert plan (bigFast P cert) (mid ++ boxCells) (.base (.data S.layout.dFk))
        (encodeFirFixedKeyBox S.layout tbl) wFkBox ∧
      ((bigFast P cert).isPtrData S.layout.dFk = true →
        ∃ a, wFkBox = .ptr (.enum (dataQName S.layout.dFk)) a) ∧
      ((bigFast P cert).isPtrData S.layout.dFk = false →
        wFkBox.type = .enum (dataQName S.layout.dFk)) := by
  have hAlloc : FirValAllocOk P cert plan (.data S.layout.dFk) (.base (.data S.layout.dFk))
      (encodeFirFixedKeyBox S.layout tbl) := by
    unfold checkFixedKeySchema at hSchema
    simp only [Bool.and_eq_true] at hSchema
    obtain ⟨⟨⟨⟨⟨⟨hNat, hNode⟩, hLk⟩, hCirc⟩, hU64⟩, hData⟩, hBox⟩ := hSchema
    -- 1. Nat lists
    have hNatOk : ∀ (xs : List Nat),
        (match checkCtorRow P cert S.dNatList S.natConsIdx S.layout.cNatCons with
         | some (sh0 :: _) =>
           match checkListSchema P cert plan S.dNatList S.natNilIdx S.natConsIdx
               S.layout.cNatNil S.layout.cNatCons sh0 with
           | some elemR => xs.all (fun v => shapeAcceptsNatVal sh0 v && natFitsBigRep elemR v)
           | none => false
         | _ => false) = true →
        FirValAllocOk P cert plan (.data S.dNatList) (.base (.data S.dNatList))
          (encodeFirList S.layout.cNatNil S.layout.cNatCons (xs.map fun v => .lit (.nat v))) := by
      intro xs hxs
      cases hcr : checkCtorRow P cert S.dNatList S.natConsIdx S.layout.cNatCons with
      | none => simp [hcr] at hxs
      | some flN =>
      cases flN with
      | nil => simp [hcr] at hxs
      | cons sh0 flRest =>
        simp only [hcr] at hxs
        cases hls : checkListSchema P cert plan S.dNatList S.natNilIdx S.natConsIdx
            S.layout.cNatNil S.layout.cNatCons sh0 with
        | none => simp [hls] at hxs
        | some elemR =>
          simp only [hls, List.all_eq_true, Bool.and_eq_true] at hxs
          apply encodeFirList_allocOk hls
          intro v hv
          obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hv
          exact .nat (hxs n hn).1 (hxs n hn).2
    have hMetaOk : FirValAllocOk P cert plan (.data S.dNatList) (.base (.data S.dNatList))
        (encodeFirList S.layout.cNatNil S.layout.cNatCons (tbl.metaVals.map fun v => .lit (.nat v))) := by
      apply hNatOk
      cases hcr : checkCtorRow P cert S.dNatList S.natConsIdx S.layout.cNatCons with
      | none => simp [hcr] at hNat
      | some flN => cases flN with
        | nil => simp [hcr] at hNat
        | cons sh0 _ =>
          simp only [hcr] at hNat ⊢
          cases hls : checkListSchema P cert plan S.dNatList S.natNilIdx S.natConsIdx
              S.layout.cNatNil S.layout.cNatCons sh0 with
          | none => simp [hls] at hNat
          | some elemR => simp only [hls, Bool.and_eq_true] at hNat ⊢; exact hNat.1.1.1
    have hIdsOk : FirValAllocOk P cert plan (.data S.dNatList) (.base (.data S.dNatList))
        (encodeFirList S.layout.cNatNil S.layout.cNatCons (tbl.ids.map fun v => .lit (.nat v))) := by
      apply hNatOk
      cases hcr : checkCtorRow P cert S.dNatList S.natConsIdx S.layout.cNatCons with
      | none => simp [hcr] at hNat
      | some flN => cases flN with
        | nil => simp [hcr] at hNat
        | cons sh0 _ =>
          simp only [hcr] at hNat ⊢
          cases hls : checkListSchema P cert plan S.dNatList S.natNilIdx S.natConsIdx
              S.layout.cNatNil S.layout.cNatCons sh0 with
          | none => simp [hls] at hNat
          | some elemR => simp only [hls, Bool.and_eq_true] at hNat ⊢; exact hNat.1.1.2
    have hWtOk : FirValAllocOk P cert plan (.data S.dNatList) (.base (.data S.dNatList))
        (encodeFirList S.layout.cNatNil S.layout.cNatCons (tbl.weights.map fun v => .lit (.nat v))) := by
      apply hNatOk
      cases hcr : checkCtorRow P cert S.dNatList S.natConsIdx S.layout.cNatCons with
      | none => simp [hcr] at hNat
      | some flN => cases flN with
        | nil => simp [hcr] at hNat
        | cons sh0 _ =>
          simp only [hcr] at hNat ⊢
          cases hls : checkListSchema P cert plan S.dNatList S.natNilIdx S.natConsIdx
              S.layout.cNatNil S.layout.cNatCons sh0 with
          | none => simp [hls] at hNat
          | some elemR => simp only [hls, Bool.and_eq_true] at hNat ⊢; exact hNat.1.2
    have hRomOk : FirValAllocOk P cert plan (.data S.dNatList) (.base (.data S.dNatList))
        (encodeFirList S.layout.cNatNil S.layout.cNatCons (tbl.romWidths.map fun v => .lit (.nat v))) := by
      apply hNatOk
      cases hcr : checkCtorRow P cert S.dNatList S.natConsIdx S.layout.cNatCons with
      | none => simp [hcr] at hNat
      | some flN => cases flN with
        | nil => simp [hcr] at hNat
        | cons sh0 _ =>
          simp only [hcr] at hNat ⊢
          cases hls : checkListSchema P cert plan S.dNatList S.natNilIdx S.natConsIdx
              S.layout.cNatNil S.layout.cNatCons sh0 with
          | none => simp [hls] at hNat
          | some elemR => simp only [hls, Bool.and_eq_true] at hNat ⊢; exact hNat.2
    -- 2. Node, Lookup, Circuit, U64 lists
    simp only [Bool.and_eq_true, beq_iff_eq] at hNode hLk hCirc hU64
    have hNodesOk : FirValAllocOk P cert plan (.data S.dNodeList) (.base (.data S.dNodeList))
        (encodeFirList S.layout.cNodeNil S.layout.cNodeCons (tbl.nodes.map (encodeFirSysNode S.layout.cNodes))) :=
      encodeFirList_allocOk hNode.1 _ fun v hv => by
        obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hv
        exact encodeFirSysNode_allocOk hNode.2 hr
    have hLksOk : FirValAllocOk P cert plan (.data S.dLkList) (.base (.data S.dLkList))
        (encodeFirList S.layout.cLkNil S.layout.cLkCons (tbl.lookups.map (encodeFirRowStruct S.layout.cLkRow))) :=
      encodeFirList_allocOk hLk.1 _ fun v hv => by
        obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hv
        exact encodeFirRowStruct_allocOk hLk.2 hr
    have hCircsOk : FirValAllocOk P cert plan (.data S.dCircList) (.base (.data S.dCircList))
        (encodeFirList S.layout.cCircNil S.layout.cCircCons (tbl.circuits.map (encodeFirRowStruct S.layout.cCircRow))) :=
      encodeFirList_allocOk hCirc.1 _ fun v hv => by
        obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hv
        exact encodeFirRowStruct_allocOk hCirc.2 hr
    have hTlimbsOk : FirValAllocOk P cert plan (.data S.dU64List) (.base (.data S.dU64List))
        (encodeFirList S.layout.cU64Nil S.layout.cU64Cons (tbl.tlimbs.map (encodeFirRowStruct S.layout.cU64Bytes))) :=
      encodeFirList_allocOk hU64.1.1 _ fun v hv => by
        obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hv
        exact encodeFirRowStruct_allocOk hU64.1.2 hr
    have hPrepOk : FirValAllocOk P cert plan (.data S.dU64List) (.base (.data S.dU64List))
        (encodeFirList S.layout.cU64Nil S.layout.cU64Cons (tbl.prepCap.map (encodeFirRowStruct S.layout.cU64Bytes))) :=
      encodeFirList_allocOk hU64.1.1 _ fun v hv => by
        obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hv
        exact encodeFirRowStruct_allocOk hU64.2 hr
    -- 3. FixedKeyData
    have hDataOk : FirValAllocOk P cert plan (.data S.dData) (.base (.data S.dData))
        (.ctor S.layout.cFkData (encodeFirFixedKeyDataFields S.layout tbl)) := by
      cases hcr : checkCtorRow P cert S.dData S.fkDataIdx S.layout.cFkData with
      | none => simp [hcr] at hData
      | some flD =>
        simp only [hcr, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hData
        obtain ⟨hflEq, hallD⟩ := hData
        obtain ⟨D, entry, hd, hc, hp, hk, har⟩ := checkCtorRow_spec hcr
        subst hflEq
        have hf0 : bigDataFieldRep plan (bigFast P cert) S.dData S.fkDataIdx.1 0 (.data S.dNatList) = .base (.data S.dNatList) := by
          simpa using hallD 0 (by decide)
        have hf1 : bigDataFieldRep plan (bigFast P cert) S.dData S.fkDataIdx.1 1 (.data S.dNodeList) = .base (.data S.dNodeList) := by
          simpa using hallD 1 (by decide)
        have hf2 : bigDataFieldRep plan (bigFast P cert) S.dData S.fkDataIdx.1 2 (.data S.dNatList) = .base (.data S.dNatList) := by
          simpa using hallD 2 (by decide)
        have hf3 : bigDataFieldRep plan (bigFast P cert) S.dData S.fkDataIdx.1 3 (.data S.dLkList) = .base (.data S.dLkList) := by
          simpa using hallD 3 (by decide)
        have hf4 : bigDataFieldRep plan (bigFast P cert) S.dData S.fkDataIdx.1 4 (.data S.dCircList) = .base (.data S.dCircList) := by
          simpa using hallD 4 (by decide)
        have hf5 : bigDataFieldRep plan (bigFast P cert) S.dData S.fkDataIdx.1 5 (.data S.dU64List) = .base (.data S.dU64List) := by
          simpa using hallD 5 (by decide)
        have hf6 : bigDataFieldRep plan (bigFast P cert) S.dData S.fkDataIdx.1 6 (.data S.dU64List) = .base (.data S.dU64List) := by
          simpa using hallD 6 (by decide)
        have hf7 : bigDataFieldRep plan (bigFast P cert) S.dData S.fkDataIdx.1 7 (.data S.dNatList) = .base (.data S.dNatList) := by
          simpa using hallD 7 (by decide)
        have hf8 : bigDataFieldRep plan (bigFast P cert) S.dData S.fkDataIdx.1 8 (.data S.dNatList) = .base (.data S.dNatList) := by
          simpa using hallD 8 (by decide)
        exact FirValAllocOk.data hd hc hp hk (by simpa [encodeFirFixedKeyDataFields] using har) har
          (.cons (hf0 ▸ hMetaOk) (.cons (hf1 ▸ hNodesOk) (.cons (hf2 ▸ hIdsOk)
            (.cons (hf3 ▸ hLksOk) (.cons (hf4 ▸ hCircsOk) (.cons (hf5 ▸ hTlimbsOk)
              (.cons (hf6 ▸ hPrepOk) (.cons (hf7 ▸ hWtOk) (.cons (hf8 ▸ hRomOk) .nil)))))))))
    -- 4. FixedKeyBox
    unfold encodeFirFixedKeyBox
    cases hbr : S.layout.boxHasRest with
    | false =>
      simp only [hbr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBox ⊢
      obtain ⟨_, hcrBox, hf0⟩ := hBox
      obtain ⟨D, entry, hd, hc, hp, hk, har⟩ := checkCtorRow_spec hcrBox
      exact FirValAllocOk.data hd hc hp hk (by simpa using har) har (.cons (hf0 ▸ hDataOk) .nil)
    | true =>
      simp only [hbr, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBox ⊢
      obtain ⟨hcrNil, ⟨hcrBox, hf0⟩, hf1⟩ := hBox
      obtain ⟨Dn, en, hdn, hcn, hpn, hkn, harn⟩ := checkCtorRow_spec hcrNil
      obtain ⟨Db, eb, hdb, hcb, hpb, hkb, harb⟩ := checkCtorRow_spec hcrBox
      have hNilOk : FirValAllocOk P cert plan (.data S.layout.dFk) (.base (.data S.layout.dFk))
          (.ctor S.layout.cFkNil []) :=
        FirValAllocOk.data hdn hcn hpn hkn (by simpa using harn) harn .nil
      exact FirValAllocOk.data hdb hcb hpb hkb (by simpa using harb) harb
        (.cons (hf0 ▸ hDataOk) (.cons (hf1 ▸ hNilOk) .nil))
  obtain ⟨cells, w, hbtvr, hty⟩ := hAlloc.alloc mid
  exact ⟨hAlloc.valOk, cells, w, hbtvr, hty S.layout.dFk rfl⟩

/-! ## Section 7: Fixed Split Entry ABI, Source Alignment, and Certified Gate -/

/-! ### 7a. Fixed-`IxVM`-VK Direct Entry ABI (`AggrSplitFixed`) -/

private theorem fixedKeyNil_btvr_valOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {S : FixedKeySchema} {tbl : FlatFixedTables} {fk : AggrStreamABI.FixedKeyBoxDesc}
    {mid : Heap GLF} {wFkNil : SourceValue GLF}
    (hSchema : checkFixedKeySchema P cert plan S tbl = true)
    (hEnum : fk.enumName = TypedRep.dataName S.layout.dFk)
    (hPtrEq : fk.isPtr = (bigFast P cert).isPtrData S.layout.dFk)
    (hNilCtor : fk.nilCtor = ctorNameOf S.fkNilIdx.2 S.layout.cFkNil.key)
    (hShape :
      (fk.isPtr = false ∧ wFkNil = .construct (qualified fk.enumName) fk.nilCtor []) ∨
      (fk.isPtr = true ∧ ∃ a, wFkNil = .ptr (.enum (qualified fk.enumName)) a ∧
        mid[a]? = some (.construct (qualified fk.enumName) fk.nilCtor []))) :
    IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc (.data S.layout.dFk)
      (.ctor S.layout.cFkNil []) ∧
    BTVR P cert plan (bigFast P cert) mid (.base (.data S.layout.dFk))
      (.ctor S.layout.cFkNil []) wFkNil := by
  unfold checkFixedKeySchema at hSchema
  simp only [Bool.and_eq_true] at hSchema
  have hNilCr : checkCtorRow P cert S.layout.dFk S.fkNilIdx S.layout.cFkNil = some [] := by
    have hBox := hSchema.2
    cases hbr : S.layout.boxHasRest <;>
      simp only [hbr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBox
    · exact hBox.1
    · exact hBox.1
  obtain ⟨Dn, en, hdn, hcn, hpn, hkn, harn⟩ := checkCtorRow_spec hNilCr
  have hQName : qualified fk.enumName = dataQName S.layout.dFk := by
    rw [hEnum]; rfl
  refine ⟨.data hdn (List.mem_of_getElem? hcn) .nil, ?_⟩
  rcases hShape with ⟨hfp, rfl⟩ | ⟨hfp, a, rfl, hAt⟩
  · have hptrFalse : (bigFast P cert).isPtrData S.layout.dFk = false := hPtrEq.symm.trans hfp
    rw [hQName, hNilCtor]
    exact BTVR.dataVal hptrFalse hdn hcn hpn hkn (by simpa using harn) harn .nil
  · have hptrTrue : (bigFast P cert).isPtrData S.layout.dFk = true := hPtrEq.symm.trans hfp
    rw [hQName] at hAt ⊢
    rw [hNilCtor] at hAt
    exact BTVR.dataPtrVal hptrTrue hAt hdn hcn hpn hkn (by simpa using harn) harn .nil

private theorem plainFixedNilExpr (fk : AggrStreamABI.FixedKeyBoxDesc) :
    Lower.isPlainExpr (AggrStreamABI.fixedNilExpr fk) = true := by
  unfold AggrStreamABI.fixedNilExpr
  cases fk.isPtr <;> rfl

private theorem fixedNilExpr_sound {world : World GLF} {fk : AggrStreamABI.FixedKeyBoxDesc}
    (fkLocal : Lower.hasDoubleColon fk.enumName.toList = false)
    {depth : Nat} {env : Environment GLF Nat} {h h' : Heap GLF} {v : SourceValue GLF}
    (ev : EvalExprN world depth [] env (qualifyExprF GLF (AggrStreamABI.fixedNilExpr fk)) h v h') :
    Heap.Extends h h' ∧
    HeapOrdered.HeapOrdered h' h'.length v ∧
    ((fk.isPtr = false ∧ v = .construct (qualified fk.enumName) fk.nilCtor []) ∨
     (fk.isPtr = true ∧ ∃ a, v = .ptr (.enum (qualified fk.enumName)) a ∧
       h'[a]? = some (.construct (qualified fk.enumName) fk.nilCtor []))) := by
  have hq : qualifyName fk.enumName = qualified fk.enumName := by
    simp [Lower.qualifyName, fkLocal]
  unfold AggrStreamABI.fixedNilExpr at ev
  cases hptr : fk.isPtr with
  | false =>
    simp only [hptr, Bool.false_eq_true, ↓reduceIte, qualifyExprF, Lower.qualifyExpr,
      Generic.Expr.map, hq, List.map_nil, Option.map_some] at ev
    cases ev with
    | construct hargs =>
      cases hargs
      refine ⟨.refl h, ?_, .inl ⟨rfl, ?_⟩⟩
      · simp [HeapOrdered.HeapOrdered]
      · simp [SourceSemantics.instanceName, Generic.Instance.symbol]
  | true =>
    simp only [hptr, ↓reduceIte, qualifyExprF, Lower.qualifyExpr,
      Generic.Expr.map, hq, List.map_nil, Option.map_some] at ev
    cases ev with
    | store inner =>
      cases inner with
      | construct hargs =>
        cases hargs
        have hSym : SourceSemantics.instanceName [] (qualified fk.enumName) (some []) =
            qualified fk.enumName := by
          simp [SourceSemantics.instanceName, Generic.Instance.symbol]
        rw [hSym]
        have hAt : (h ++ [.construct (qualified fk.enumName) fk.nilCtor []])[h.length]? =
            some (.construct (qualified fk.enumName) fk.nilCtor []) := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        refine ⟨⟨[_], rfl⟩, ?_, .inr ⟨rfl, h.length, by simp [Value.type], hAt⟩⟩
        unfold HeapOrdered.HeapOrdered
        exact ⟨by simp, _, hAt, by simp [HeapOrdered.HeapOrdered]⟩

/-- Body of the direct bridge for `AggrSplitFixed` (`AggrStreamABI.bridgeDirectFixed`). -/
def directBridgeFixedBody (fk : AggrStreamABI.FixedKeyBoxDesc) (d : RecursiveEntry.Layout)
    (root : FunId) (slots : List (String × Nat × Nat)) : Lower.Expr :=
  Lower.callE (funName root)
    ([AggrStreamABI.fixedNilExpr fk,
      RecursiveEntry.checkedDigest d "allowed_digest",
      RecursiveEntry.checkedDigest d "out_claim_digest"]
      ++ slots.map (fun s => Lower.vE s.1))

/-- Bridge function of a fixed direct entry. -/
def directBridgeFixedFn (e : DirectEntryOrd.DirectEntry) (fk : AggrStreamABI.FixedKeyBoxDesc)
    (d : RecursiveEntry.Layout) (root : FunId) : Lower.Fn :=
  { name := e.bridgeName
    params := DirectEntryOrd.digestNames.map (·, .array .field 8) ++
      e.slots.map (fun s => (s.1, .named d.bytes.enumName []))
    result := .field
    body := directBridgeFixedBody fk d root e.slots }

/-- Soundness of the fixed-key direct bridge: checks both public digests, allocates `FixedKeyBox.nil`,
and passes `(wFkNil :: sd :: cd :: vs)` to `root`. -/
theorem directBridgeFixed_sound {world : World GLF}
    (fk : AggrStreamABI.FixedKeyBoxDesc) (d : RecursiveEntry.Layout) (root : FunId)
    {bridgeName : String} {slots : List (String × Nat × Nat)}
    (fkLocal : Lower.hasDoubleColon fk.enumName.toList = false)
    (digestLocal : Lower.hasDoubleColon d.digest.enumName.toList = false)
    (field : Gadgets.FieldCompatible GLF) (ops : KernelPrimContracts world)
    (io : WitnessIO.IxVMIOWorld world)
    (word : Gadgets.WorldHasFn world (qualified ParamsEntry.checkU32Name) ["x"]
      (qualifyExprF GLF ParamsEntry.checkU32Body))
    (nodup : (DirectEntryOrd.digestNames ++ slots.map Prod.fst).Nodup)
    (hBridge : Gadgets.WorldHasFn world (qualified bridgeName)
      (DirectEntryOrd.digestNames ++ slots.map Prod.fst)
      (qualifyExprF GLF (directBridgeFixedBody fk d root slots)))
    {ds dc r : SourceValue GLF} {vs : List (SourceValue GLF)} {h h' : Heap GLF}
    (len : vs.length = slots.length)
    (ev : EvalFn world (qualified bridgeName) (ds :: dc :: vs) h r h') :
    ∃ wFkNil sd cd mid,
      Heap.Extends h mid ∧
      HeapOrdered.HeapOrdered mid mid.length wFkNil ∧
      ((fk.isPtr = false ∧ wFkNil = .construct (qualified fk.enumName) fk.nilCtor []) ∨
       (fk.isPtr = true ∧ ∃ a, wFkNil = .ptr (.enum (qualified fk.enumName)) a ∧
         mid[a]? = some (.construct (qualified fk.enumName) fk.nilCtor []))) ∧
      RecursiveEntry.InputDigest d mid ds sd ∧
      RecursiveEntry.InputDigest d mid dc cd ∧
      EvalFn world (qualified (funName root)) (wFkNil :: sd :: cd :: vs) mid r h' := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have plain : Lower.isPlainExpr (qualifyExprF GLF (directBridgeFixedBody fk d root slots)) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    simp only [directBridgeFixedBody, Lower.callE, Lower.isPlainExpr, Lower.isPlainList_iff,
      List.mem_append, List.mem_cons, List.mem_map]
    rintro x ((rfl | rfl | rfl | h) | ⟨s, _, rfl⟩)
    · exact plainFixedNilExpr fk
    · exact DirectEntryOrd.plainCheckedDigest d _
    · exact DirectEntryOrd.plainCheckedDigest d _
    · cases h
    · rfl
  obtain ⟨_, run⟩ := Backward.evalFnN_plain_inv hBridge plain evN
  have qc : qualifyExprF GLF (directBridgeFixedBody fk d root slots) =
      .call (qualified (funName root)) (some [])
        (qualifyExprF GLF (AggrStreamABI.fixedNilExpr fk) ::
          qualifyExprF GLF (RecursiveEntry.checkedDigest d "allowed_digest") ::
          qualifyExprF GLF (RecursiveEntry.checkedDigest d "out_claim_digest") ::
          (slots.map Prod.fst).map Generic.Expr.var) := by
    simp [directBridgeFixedBody, Lower.callE, Lower.vE, qualifyExprF, Lower.qualifyExpr,
      Generic.Expr.map, Lower.qualifyName_funName, List.map_map, Function.comp_def]
  rw [qc] at run
  obtain ⟨_, args, mid, _, evArgs, call⟩ := Backward.evalExprN_call_inv run
  cases evArgs with | cons eFk tFk =>
  cases tFk with | cons e0 t0 =>
  cases t0 with | cons e1 rest =>
  have find : ∀ p ∈ (DirectEntryOrd.digestNames ++ slots.map Prod.fst).zip (ds :: dc :: vs),
      ((DirectEntryOrd.digestNames ++ slots.map Prod.fst).zip (ds :: dc :: vs)).find? (·.1 == p.1) =
        some p := by
    intro p mem
    apply DirectEntryOrd.find_of_nodup _ mem
    rw [List.map_fst_zip (by simp [DirectEntryOrd.digestNames, len])]
    exact nodup
  have lookup (n : String) (v : SourceValue GLF) (mem : (n, v) ∈
      (DirectEntryOrd.digestNames ++ slots.map Prod.fst).zip (ds :: dc :: vs)) :=
    find (n, v) mem
  obtain ⟨extFk, hoFk, hFkShape⟩ := fixedNilExpr_sound fkLocal eFk
  obtain ⟨xs, ext0, eqa, repa⟩ := RecursiveEntry.checkedDigest_sound d digestLocal field ops io
    word (name := "allowed_digest") (pub := ds) (lookup _ _ (by simp [DirectEntryOrd.digestNames])) e0
  obtain ⟨ys, ext1, eqc, repc⟩ := RecursiveEntry.checkedDigest_sound d digestLocal field ops io
    word (name := "out_claim_digest") (pub := dc) (lookup _ _ (by simp [DirectEntryOrd.digestNames])) e1
  obtain ⟨rfl, rfl⟩ := TypedBackward.evalArgsN_map_var (ks := slots.map Prod.fst) (ws := vs)
    (by simp [len]) (fun p mem => find p (by
      rw [show ds :: dc :: vs = [ds, dc] ++ vs from rfl, List.zip_append (by rfl)]
      exact List.mem_append_right _ mem)) rest
  have ext01 : Heap.Extends _ _ := ext0.trans ext1
  exact ⟨_, _, _, _, extFk.trans ext01, heapOrdered_extends ext01 hoFk,
    (by
      rcases hFkShape with h | ⟨hp, a, hval, hAt⟩
      · exact .inl h
      · obtain ⟨suf, hsuf⟩ := ext01
        refine .inr ⟨hp, a, hval, ?_⟩
        rw [hsuf, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hAt).1]
        exact hAt),
    (show RecursiveEntry.InputDigest d _ ds _ from ⟨xs, eqa, repa⟩).mono ext1,
    ⟨ys, eqc, repc⟩, call.toEvalFn⟩

private theorem inputDigest_heapOrdered {d : RecursiveEntry.Layout}
    (hNoLimbs : d.wordTypes.all (· != limbsTy) = true)
    {h : Heap GLF} {pub v : SourceValue GLF}
    (hd : RecursiveEntry.InputDigest d h pub v) :
    HeapOrdered.HeapOrdered h h.length v := by
  obtain ⟨fields, rfl, hrel⟩ := hd
  have hAux : ∀ {specs : List (Lower.Ty × Nat)} {fs : List (SourceValue GLF)},
      (∀ p ∈ specs, p.1 ≠ limbsTy) →
      List.Forall₂ (RecursiveEntry.DigestField h pub) specs fs →
      ∀ u ∈ fs, HeapOrdered.HeapOrdered h h.length u := by
    intro specs fs hne hr
    induction hr with
    | nil => intro _ hu; cases hu
    | @cons p u sp rest hpf _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxRest
      · obtain ⟨n, _, _, hEnc⟩ := hpf
        have hneLimbs : p.1 ≠ limbsTy := hne p (List.mem_cons_self ..)
        by_cases hobj : (p.1 == Lower.objTy) = true
        · simp only [hobj, ↓reduceIte] at hEnc
          rw [hEnc]
          unfold HeapOrdered.HeapOrdered
          intro y hy
          simp only [List.mem_singleton] at hy
          subst hy
          exact HeapOrdered.HeapOrdered.field _ _
        · have hnb : (p.1 == limbsTy) = false := beq_false_of_ne hneLimbs
          simp only [hobj, Bool.false_eq_true, ↓reduceIte, hnb] at hEnc
          rw [hEnc]
          exact HeapOrdered.HeapOrdered.field _ _
      · exact ih (fun q hq => hne q (List.mem_cons_of_mem _ hq)) x hxRest
  unfold HeapOrdered.HeapOrdered
  exact hAux (fun p hp => bne_iff_ne.mp (List.all_eq_true.mp hNoLimbs _
    (by rw [(List.mem_zipIdx hp).2.2]; exact List.getElem_mem _))) hrel

private theorem findCtorFields_of_single {enums : List Generic.EnumDecl} {en : String}
    {ed : Generic.EnumDecl} {c : Generic.ConstructorDecl}
    (hed : enums.find? (·.name == en) = some ed) (hcs : ed.constructors = [c]) :
    InlineFuseProof.findCtorFields enums en c.name = some c.fields := by
  simp [InlineFuseProof.findCtorFields, hed, hcs]

private theorem findCtorFields_of_two {enums : List Generic.EnumDecl} {en : String}
    {ed : Generic.EnumDecl} {cNil cCons : Generic.ConstructorDecl}
    (hed : enums.find? (·.name == en) = some ed)
    (hlen : ed.constructors.length = 2)
    (hnil : ed.constructors.find? (·.fields.isEmpty) = some cNil)
    (hcons : ed.constructors.find? (!·.fields.isEmpty) = some cCons)
    {c : String} {fts : List Lower.Ty}
    (hf : InlineFuseProof.findCtorFields enums en c = some fts) :
    fts = [] ∨ fts = cCons.fields := by
  simp only [InlineFuseProof.findCtorFields, hed] at hf
  cases hfc : ed.constructors.find? (·.name == c) with
  | none => simp [hfc] at hf
  | some ct =>
    simp only [hfc, Option.map_some, Option.some.injEq] at hf
    subst hf
    have hctMem : ct ∈ ed.constructors := List.mem_of_find?_eq_some hfc
    have hnilMem : cNil ∈ ed.constructors := List.mem_of_find?_eq_some hnil
    have hnilEmpty : cNil.fields = [] := List.isEmpty_iff.mp (by simpa using List.find?_some hnil)
    have hconsMem : cCons ∈ ed.constructors := List.mem_of_find?_eq_some hcons
    have hconsNe : cCons.fields.isEmpty = false := by
      have := List.find?_some hcons; simpa using this
    cases hlist : ed.constructors with
    | nil => simp [hlist] at hlen
    | cons a rest =>
    cases rest with
    | nil => simp [hlist] at hlen
    | cons b rest2 =>
    cases rest2 with
    | cons _ _ => simp [hlist] at hlen
    | nil =>
      rw [hlist] at hctMem hnilMem hconsMem
      rcases List.mem_cons.mp hctMem with rfl | hctB
      · rcases List.mem_cons.mp hnilMem with rfl | hnilB
        · exact .inl hnilEmpty
        · have hnilEq : cNil = b := List.mem_singleton.mp hnilB
          rcases List.mem_cons.mp hconsMem with rfl | hconsB
          · exact .inr rfl
          · have hconsEq : cCons = b := List.mem_singleton.mp hconsB
            rw [← hnilEq] at hconsEq
            rw [hconsEq, hnilEmpty] at hconsNe; simp at hconsNe
      · have hctEq : ct = b := List.mem_singleton.mp hctB
        subst hctEq
        rcases List.mem_cons.mp hnilMem with hnilA | hnilB
        · rcases List.mem_cons.mp hconsMem with hconsA | hconsB
          · rw [← hnilA] at hconsA
            rw [hconsA, hnilEmpty] at hconsNe; simp at hconsNe
          · exact .inr (congrArg Generic.ConstructorDecl.fields (List.mem_singleton.mp hconsB).symm)
        · exact .inl (by rw [← List.mem_singleton.mp hnilB]; exact hnilEmpty)

/-- Structural specification extracted from `AggrStreamABI.layoutForFixed`. -/
structure FixedFieldsSpec (program : Generic.Program Nat) (root : FunId) (n : Nat)
    (fk : AggrStreamABI.FixedKeyBoxDesc) (d : RecursiveEntry.Layout) : Prop where
  target : ∃ f, program.functions.find? (·.name == funName root) = some f ∧
    f.params.map Prod.snd =
      (if fk.isPtr then .ptr (.named fk.enumName []) else .named fk.enumName []) ::
      .named d.digest.enumName [] :: .named d.digest.enumName [] ::
      List.replicate n (.named d.bytes.enumName [])
  digest : InlineFuseProof.findCtorFields program.enums d.digest.enumName d.digest.mkCtor =
    some d.wordTypes
  bytes : ∀ c fts, InlineFuseProof.findCtorFields program.enums d.bytes.enumName c = some fts →
    fts = [] ∨ fts = [.field, .ptr (.named d.bytes.enumName [])]

set_option maxHeartbeats 500000 in
private theorem layoutForFixed_spec {program : Generic.Program Nat} {root : FunId} {n : Nat}
    {fk : AggrStreamABI.FixedKeyBoxDesc} {dLay : AggrStreamABI.Layout}
    (hok : AggrStreamABI.layoutForFixed program root n = .ok (fk, dLay))
    (hNoBoxHead : dLay.boxedBytes = false) (hNoBoxTail : dLay.boxedTail = false)
    (hNoLimbs : dLay.core.byteIsLimbs = false) :
    FixedFieldsSpec program root n fk dLay.core := by
  dsimp only [AggrStreamABI.layoutForFixed, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hok
  split at hok
  · rename_i target htf
    split at hok
    · rename_i n0 fkTy n1 sys n2 claims n3 keyBytes rest hp
      cases hsig : ((rest.length + 1 == n) && (sys == claims) &&
          rest.all (fun param => param.2 == keyBytes) &&
          (target.result == .field) && target.typeParams.isEmpty) with
      | false => simp only [hsig, Bool.not_false, ↓reduceIte] at hok; cases hok
      | true =>
        simp only [hsig, Bool.not_true, ↓reduceIte] at hok
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsig
        obtain ⟨⟨⟨⟨hrestLen, hsysEq⟩, hrestAll⟩, _⟩, _⟩ := hsig
        split at hok
        case h_3 => cases hok
        all_goals (
          rename_i fkEnum
          split at hok
          · rename_i fkDecl hfkD
            split at hok
            · rename_i fkNil hfkN
              split at hok
              · split at hok
                · rename_i digestName
                  split at hok
                  · rename_i ed hed
                    split at hok
                    · rename_i ctor hcs
                      split at hok
                      · split at hok
                        · rename_i listName
                          split at hok
                          · rename_i listDecl hld
                            split at hok
                            · rename_i nilC hln
                              split at hok
                              · rename_i consC hlc
                                split at hok
                                · rename_i head tail hcf
                                  cases hldOk : (listDecl.typeParams.isEmpty && (listDecl.constructors.length == 2)) with
                                  | false => simp only [hldOk, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
                                  | true =>
                                    simp only [hldOk, ↓reduceIte] at hok
                                    have hldLen : listDecl.constructors.length = 2 :=
                                      beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hldOk).2
                                    cases htailOk : ((tail == .ptr (.named listName [])) || (tail == Lower.objTy)) with
                                    | false => simp only [htailOk, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
                                    | true =>
                                      simp only [htailOk, ↓reduceIte] at hok
                                      cases hheadOk : ((head == Lower.objTy) || (head == .field) ||
                                          ((head == BigNatLower.limbsTy) && !(tail == Lower.objTy))) with
                                      | false => simp only [hheadOk, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
                                      | true =>
                                        simp only [hheadOk, ↓reduceIte] at hok
                                        have hFinish : ∀ (fkIsPtr : Bool),
                                            (⟨fkEnum, fkNil.name, fkIsPtr⟩ : AggrStreamABI.FixedKeyBoxDesc) = fk ∧
                                            (⟨⟨⟨digestName, ctor.name⟩, ctor.fields, ⟨listName, nilC.name, consC.name⟩,
                                              head == BigNatLower.limbsTy⟩,
                                              head == Lower.objTy, tail == Lower.objTy⟩ : AggrStreamABI.Layout) = dLay →
                                            (if fkIsPtr then .ptr (.named fkEnum []) else .named fkEnum []) ::
                                              .named digestName [] :: claims :: .named listName [] :: rest.map Prod.snd =
                                              target.params.map Prod.snd →
                                            FixedFieldsSpec program root n fk dLay.core := by
                                          rintro fkIsPtr ⟨rfl, rfl⟩ hPMap
                                          simp only at hNoBoxHead hNoBoxTail hNoLimbs
                                          have hTailEq : tail = .ptr (.named listName []) := by
                                            simp only [hNoBoxTail, Bool.or_false, beq_iff_eq] at htailOk
                                            exact htailOk
                                          have hHeadEq : head = .field := by
                                            simp only [hNoBoxHead, hNoLimbs, Bool.false_or, Bool.false_and,
                                              Bool.or_false, beq_iff_eq] at hheadOk
                                            exact hheadOk
                                          refine ⟨⟨target, htf, ?_⟩, findCtorFields_of_single hed hcs, ?_⟩
                                          · rw [← hPMap, ← hsysEq]
                                            congr 1; congr 1; congr 1
                                            rw [← hrestLen, List.replicate_succ]
                                            congr 1
                                            apply List.ext_getElem
                                            · simp only [List.length_map, List.length_replicate]
                                            · intro j hj1 hj2
                                              simp only [List.length_map] at hj1
                                              simp only [List.getElem_map, List.getElem_replicate]
                                              exact hrestAll rest[j] (List.getElem_mem hj1)
                                          · intro c fts hfind
                                            rcases findCtorFields_of_two hld hldLen hln hlc hfind with h0 | h1
                                            · exact .inl h0
                                            · exact .inr (by rw [h1, hcf, hHeadEq, hTailEq])
                                        split at hok
                                        · split at hok
                                          · split at hok
                                            · split at hok
                                              · split at hok
                                                · exact hFinish _ (Prod.mk.inj (Except.ok.inj hok)) (by rw [hp]; rfl)
                                                · cases hok
                                              · exact hFinish _ (Prod.mk.inj (Except.ok.inj hok)) (by rw [hp]; rfl)
                                            · cases hok
                                          · cases hok
                                        · exact hFinish _ (Prod.mk.inj (Except.ok.inj hok)) (by rw [hp]; rfl)
                                · cases hok
                              · cases hok
                            · cases hok
                          · cases hok
                        · cases hok
                      · cases hok
                    · cases hok
                  · cases hok
                · cases hok
              · cases hok
            · cases hok
          · cases hok)
    · cases hok
  · cases hok

private theorem fixedRootArgsOk {program : Generic.Program Nat} {root : FunId} {n : Nat}
    {fk : AggrStreamABI.FixedKeyBoxDesc} {d : RecursiveEntry.Layout}
    (spec : FixedFieldsSpec program root n fk d) {mid : Heap GLF}
    {wFkNil ds dc sd cd : SourceValue GLF} {vs : List (SourceValue GLF)} (len : vs.length = n)
    (hoFk : HeapOrdered.HeapOrdered mid mid.length wFkNil)
    (hsd : RecursiveEntry.InputDigest d mid ds sd) (hcd : RecursiveEntry.InputDigest d mid dc cd)
    (ords : ∀ v ∈ vs, HeapOrdered.SpineOrd mid mid.length v) :
    RootValOk.RootArgsOk program root mid (wFkNil :: sd :: cd :: vs) := by
  obtain ⟨f', hf', htys⟩ := spec.target
  intro f hf guard
  rw [hf'] at hf
  cases hf
  rw [htys] at guard ⊢
  unfold RootValOk.ordParamsOk at guard
  simp only [Bool.and_eq_true] at guard
  obtain ⟨hS, hl⟩ := guard
  generalize RootValOk.reachEnums _ _ = S at hS hl
  simp only [RootValOk.ordTyOkList, Bool.and_eq_true] at hl
  obtain ⟨hFk, hD, -, hL⟩ := hl
  have hhd : ∀ (h : Heap GLF) (b : Nat) (v : SourceValue GLF),
      InlineFuseProof.ValOk program.enums h b .field v :=
    fun h b v => (InlineFuseProof.ValOk_field _ _ _ _).mpr trivial
  subst len
  have bytes : ∀ (ws : List (SourceValue GLF)),
      (∀ v ∈ ws, HeapOrdered.SpineOrd mid mid.length v) →
      RootValOk.ordTyOkList S (List.replicate ws.length (.named d.bytes.enumName [])) = true →
      List.Forall₂ (InlineFuseProof.ValOk program.enums mid mid.length)
        (List.replicate ws.length (.named d.bytes.enumName [])) ws := by
    intro ws
    induction ws with
    | nil => intro _ _; exact .nil
    | cons w ws ih =>
      intro ord ok
      simp only [List.length_cons, List.replicate_succ, RootValOk.ordTyOkList,
        Bool.and_eq_true] at ok ⊢
      exact .cons (RootValOk.valOk_spine ok.1 spec.bytes hhd (ord w (by simp)))
        (ih (fun v m => ord v (by simp [m])) ok.2)
  exact .cons (RootValOk.valOk_of_heapOrdered hS mid.length _ wFkNil hFk hoFk)
    (.cons (RecursiveEntry.valOk_inputDigest hS hD spec.digest hsd)
      (.cons (RecursiveEntry.valOk_inputDigest hS hD spec.digest hcd) (bytes vs ords hL)))

private def slotForFixed? (P : Program) (cert : ShapeCert) (id : Nat) (ctorName : String) :
    Option RecursiveFirInput.CtorSlot := do
  let D ← cert.data? id
  let (entry, idx) ← P.ctors.zipIdx.find? (fun (entry, idx) => ctorNameOf idx entry.key == ctorName)
  let ((_, fields), ci) ← D.ctors.zipIdx.find? (fun ((key, _), _) => key == entry.key)
  return ⟨id, idx, ci, fields⟩

/-- Resolve `(dFk, digestSlot, bytesLayout)` for a fixed-key aggregation root whose leading
parameter is `FixedKeyBox`. -/
def resolveFixedLayouts (P : Program) (cert : ShapeCert) (root : FunId)
    (fk : AggrStreamABI.FixedKeyBoxDesc) (d : RecursiveEntry.Layout) :
    Option (Nat × RecursiveFirInput.CtorSlot × RecursiveFirInput.BytesLayout) := do
  let .data dFk :: .data dg :: .data dg' :: .data byteId :: _ := (cert.fn root).params | none
  guard (TypedRep.dataName dFk == fk.enumName && dg == dg' &&
    TypedRep.dataName dg == d.digest.enumName && TypedRep.dataName byteId == d.bytes.enumName)
  let digest ← slotForFixed? P cert dg d.digest.mkCtor
  let n ← slotForFixed? P cert byteId d.bytes.nilCtor
  let c ← slotForFixed? P cert byteId d.bytes.consCtor
  let [h, t] := c.fields | none
  guard n.fields.isEmpty
  let list : StructuredEntry.ByteListLayout :=
    ⟨byteId, n.index, c.index, d.bytes.nilCtor, d.bytes.consCtor⟩
  return (dFk, digest, ⟨list, n.caseIndex, c.caseIndex, h, t⟩)

def fixedArgShapes (dFk : Nat) (digest : RecursiveFirInput.CtorSlot)
    (bytes : RecursiveFirInput.BytesLayout) (n : Nat) : List Shape :=
  .data dFk :: DirectFirInput.argShapes digest bytes n

def fixedArgReps (dFk : Nat) (digest : RecursiveFirInput.CtorSlot)
    (bytes : RecursiveFirInput.BytesLayout) (n : Nat) : List BigRep :=
  .base (.data dFk) :: DirectFirInput.argReps digest bytes n

def fixedInputsOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (id : FunId)
    (dFk : Nat) (d : RecursiveEntry.Layout) (digest : RecursiveFirInput.CtorSlot)
    (b : RecursiveFirInput.BytesLayout) (n : Nat) : Bool :=
  let fast := bigFast P cert
  match P.fun? id with
  | none => false
  | some fd =>
    RecursiveFirInput.digestOk P cert plan fast d digest &&
    RecursiveFirInput.bytesOk P cert plan fast d b &&
    decide (paramBigReps cert plan fast id fd = fixedArgReps dFk digest b n ∧
      (cert.fn id).params = fixedArgShapes dFk digest b n)

private theorem fixedInputs_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {id : FunId} {fd : Fun} {dFk : Nat} {d : RecursiveEntry.Layout}
    {digest : RecursiveFirInput.CtorSlot} {b : RecursiveFirInput.BytesLayout} {n : Nat}
    (selected : P.fun? id = some fd)
    (checked : fixedInputsOk P cert plan id dFk d digest b n = true)
    {h : Heap GLF} {ds dc sd cd : SourceValue GLF} {bss : List (List UInt8)}
    {vs : List (SourceValue GLF)} (len : vs.length = n)
    (sys : RecursiveEntry.InputDigest d h ds sd) (claim : RecursiveEntry.InputDigest d h dc cd)
    (slots : List.Forall₂ (RecursiveEntry.InputBytes d h) bss vs) :
    ∃ (ns nc : List Nat),
      RecursiveFirInput.PublicWords ds ns ∧ RecursiveFirInput.PublicWords dc nc ∧
      (∀ (h' : Heap GLF) (vFk : Val) (wFk : SourceValue GLF),
        Heap.Extends h h' →
        BTVR P cert plan (bigFast P cert) h' (.base (.data dFk)) vFk wFk →
        IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc (.data dFk) vFk →
        BTVRs P cert plan (bigFast P cert) h'
          (paramBigReps cert plan (bigFast P cert) id fd)
          (vFk :: DirectFirInput.encodeArgs P digest b ns nc bss) (wFk :: sd :: cd :: vs) ∧
        ValsOk cert TypedBackward.dummyEnc (cert.fn id).params
          (vFk :: DirectFirInput.encodeArgs P digest b ns nc bss)) := by
  simp only [fixedInputsOk, selected, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨dcOk, bcOk⟩, hr, hs⟩ := checked
  obtain ⟨ns, ps, d1, s1⟩ := RecursiveFirInput.inputDigest_sound dcOk sys
  obtain ⟨nc, pc, d2, s2⟩ := RecursiveFirInput.inputDigest_sound dcOk claim
  subst len
  have rest : ∀ {bss : List (List UInt8)} {vs : List (SourceValue GLF)},
      List.Forall₂ (RecursiveEntry.InputBytes d h) bss vs →
      BTVRs P cert plan (bigFast P cert) h
        (List.replicate vs.length (.base (.data b.list.dataId)))
        (bss.map (StructuredEntry.encodeBytes P b.list)) vs ∧
      ValsOk cert TypedBackward.dummyEnc (List.replicate vs.length (.data b.list.dataId))
        (bss.map (StructuredEntry.encodeBytes P b.list)) := by
    intro bss vs rel
    induction rel with
    | nil => exact ⟨.nil, .nil⟩
    | cons hx _ ih =>
      obtain ⟨bt, vo⟩ := RecursiveFirInput.inputBytes_sound bcOk hx
      exact ⟨.cons bt ih.1, .cons vo ih.2⟩
  obtain ⟨bt, vo⟩ := rest slots
  refine ⟨ns, nc, ps, pc, fun h' vFk wFk ext hbtFk hvoFk => ?_⟩
  rw [hr, hs]
  have hbtRest : BTVRs P cert plan (bigFast P cert) h'
      (DirectFirInput.argReps digest b vs.length)
      (DirectFirInput.encodeArgs P digest b ns nc bss) (sd :: cd :: vs) :=
    BigNatWholeProof.BTVRs.extend ext (.cons d1 (.cons d2 bt))
  exact ⟨.cons hbtFk hbtRest, .cons hvoFk (.cons s1 (.cons s2 vo))⟩

/-- The `DirectEntry` descriptor for `AggrSplitFixed`. -/
def fixedSplitDirectEntry : DirectEntryOrd.DirectEntry :=
  ⟨AggrStreamABI.Entry.envelopeSplitFixed.bridgeName,
   AggrStreamABI.Entry.envelopeSplitFixed.rejected,
   AggrStreamABI.Entry.envelopeSplitFixed.slots⟩

private theorem hasFnChecked {s : Generic.Source GLF} (f : Lower.Fn)
    (ok : World.checkFunction s f = true) :
    Gadgets.WorldHasFn s.world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF GLF f.body) :=
  World.worldHasFn_of_check s (InlineFuseDriverBridge.head?_ne_dollar_of_qualified f.name) ok

/-- All decidable checks of the fixed-key split direct entry `e` exported as `entry`. -/
def directEntryFixedOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (i : Nat)
    (program : Generic.Program Nat) (s : Generic.Source GLF)
    (spec : CompressionIntrinsics.AliasSpec) (e : DirectEntryOrd.DirectEntry)
    (entry : String) (S : FixedKeySchema) : Bool :=
  let internal := StructuredEntry.functionsOnly P
  match P.exports[i]? with
  | none => false
  | some root =>
    match AggrStreamABI.layoutForFixed program root e.slots.length with
    | .error _ => false
    | .ok (fk, dLay) =>
      match resolveFixedLayouts internal cert root fk dLay.core with
      | none => false
      | some (dFk, slot, b) =>
        fixedInputsOk internal cert plan root dFk dLay.core slot b e.slots.length &&
        decide (root < internal.size ∧
          dFk = S.layout.dFk ∧
          fk.enumName = TypedRep.dataName S.layout.dFk ∧
          fk.isPtr = (bigFast internal cert).isPtrData S.layout.dFk ∧
          fk.nilCtor = ctorNameOf S.fkNilIdx.2 S.layout.cFkNil.key ∧
          (retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
          dLay.boxedBytes = false ∧
          dLay.boxedTail = false ∧
          dLay.core.byteIsLimbs = false ∧
          dLay.core.wordTypes.all (· != limbsTy) = true ∧
          Lower.hasDoubleColon fk.enumName.toList = false ∧
          Lower.hasDoubleColon dLay.core.digest.enumName.toList = false ∧
          Lower.hasDoubleColon dLay.core.bytes.enumName.toList = false ∧
          (DirectEntryOrd.digestNames ++ e.slots.map Prod.fst).Nodup ∧
          spec.hasWrapper = true ∧ spec.entry = entry ∧
          spec.targetEntry = qualified (Lower.entryName i) ∧ spec.assertOk = false) &&
        World.checkFunction s ParamsEntry.checkU32Fn &&
        World.checkFunction s (DirectByteRead.readBytesFn dLay.core.bytes) &&
        World.checkFunction s (DirectByteRead.readBlocksFn dLay.core.bytes) &&
        World.checkFunction s (DirectByteRead.readSlotBytes dLay.core.bytes) &&
        World.checkFunction s (directBridgeFixedFn e fk dLay.core root) &&
        World.checkFunction s (DirectEntryOrd.directWrapper e.bridgeName e.rejected e.slots i) &&
        CompressionIntrinsics.checkAliasEntry s spec

/-- **Soundness of a checked fixed-key direct entry on Goldilocks**: an accepted public call
produces an accepting `root` call on `(wFkNil :: sd :: cd :: vs)` with `HeapOrdered`, `RootArgsOk`,
`BTVRs`/`ValsOk` for `FixedKeyBox.nil`, and `BTVRs`/`ValsOk` parametric over any replacement
`(vFk, wFk)` on any extended heap `midBig`. -/
theorem directEntryFixedOk_goldilocks {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {i : Nat} {program : Generic.Program Nat} {s : Generic.Source GLF}
    {spec : CompressionIntrinsics.AliasSpec} {e : DirectEntryOrd.DirectEntry}
    {entry : String} {S : FixedKeySchema} {tbl : FlatFixedTables}
    (hSchema : checkFixedKeySchema (StructuredEntry.functionsOnly P) cert plan S tbl = true)
    (checked : directEntryFixedOk P cert plan i program s spec e entry S = true)
    (kernel : KernelPrimSpec.checkKernelPrimWorld s = true)
    (blake : Blake3Spec.checkBlake3World s = true)
    (io : WitnessIO.checkIxvmIOFunctions s = true)
    {allowed claim : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn s.world entry [allowed, claim] h (.tuple []) h') :
    let internal := StructuredEntry.functionsOnly P
    ∃ (root : FunId) (fd : Fun) (fk : AggrStreamABI.FixedKeyBoxDesc) (dLay : AggrStreamABI.Layout)
      (slot : RecursiveFirInput.CtorSlot) (b : RecursiveFirInput.BytesLayout)
      (ns nc : List Nat) (bss : List (List UInt8))
      (wFkNil sd cd : SourceValue GLF) (vs : List (SourceValue GLF)) (mid : Heap GLF),
      P.exports[i]? = some root ∧ internal.fun? root = some fd ∧ root < internal.size ∧
      (retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
      AggrStreamABI.layoutForFixed program root e.slots.length = .ok (fk, dLay) ∧
      resolveFixedLayouts internal cert root fk dLay.core = some (S.layout.dFk, slot, b) ∧
      fk.enumName = TypedRep.dataName S.layout.dFk ∧
      fk.isPtr = (bigFast internal cert).isPtrData S.layout.dFk ∧
      Heap.Extends h mid ∧ bss.length = e.slots.length ∧ vs.length = e.slots.length ∧
      (∀ bs ∈ bss, bs.length < 2 ^ 32) ∧
      RecursiveFirInput.PublicWords allowed ns ∧ RecursiveFirInput.PublicWords claim nc ∧
      HeapOrdered.HeapOrdered mid mid.length wFkNil ∧
      HeapOrdered.HeapOrdered mid mid.length sd ∧
      HeapOrdered.HeapOrdered mid mid.length cd ∧
      (∀ v ∈ vs, HeapOrdered.HeapOrdered mid mid.length v) ∧
      BTVRs internal cert plan (bigFast internal cert) mid
        (paramBigReps cert plan (bigFast internal cert) root fd)
        (.ctor S.layout.cFkNil [] :: DirectFirInput.encodeArgs internal slot b ns nc bss)
        (wFkNil :: sd :: cd :: vs) ∧
      ValsOk cert TypedBackward.dummyEnc (cert.fn root).params
        (.ctor S.layout.cFkNil [] :: DirectFirInput.encodeArgs internal slot b ns nc bss) ∧
      (∀ (hBig : Heap GLF) (vFk : Val) (wFk : SourceValue GLF),
        Heap.Extends mid hBig →
        BTVR internal cert plan (bigFast internal cert) hBig (.base (.data S.layout.dFk)) vFk wFk →
        IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc (.data S.layout.dFk) vFk →
        BTVRs internal cert plan (bigFast internal cert) hBig
          (paramBigReps cert plan (bigFast internal cert) root fd)
          (vFk :: DirectFirInput.encodeArgs internal slot b ns nc bss) (wFk :: sd :: cd :: vs) ∧
        ValsOk cert TypedBackward.dummyEnc (cert.fn root).params
          (vFk :: DirectFirInput.encodeArgs internal slot b ns nc bss)) ∧
      EvalFn s.world (qualified (funName root)) (wFkNil :: sd :: cd :: vs) mid (.field 1) h' ∧
      RootValOk.RootArgsOk program root mid (wFkNil :: sd :: cd :: vs) := by
  let I := StructuredEntry.functionsOnly P
  cases ex : P.exports[i]? with
  | none => simp [directEntryFixedOk, ex] at checked
  | some root =>
    cases lay : AggrStreamABI.layoutForFixed program root e.slots.length with
    | error err => simp [directEntryFixedOk, ex, lay] at checked
    | ok pair =>
      rcases pair with ⟨fk, dLay⟩
      cases desc : resolveFixedLayouts I cert root fk dLay.core with
      | none =>
        simp [directEntryFixedOk, ex, lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc]
          at checked
      | some triple =>
        rcases triple with ⟨dFk, slot, b⟩
        unfold directEntryFixedOk at checked
        dsimp only at checked
        rw [ex] at checked
        simp only [lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc,
          Bool.and_eq_true, decide_eq_true_eq] at checked
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨inputs, flags⟩, word⟩, rb⟩, rk⟩, rs⟩, br⟩, wr⟩, ac⟩ := checked
        obtain ⟨size, hdFkEq, hFkEnum, hFkPtr, hFkNilCtor, ret, hBoxB, hBoxT, limbs, hNoLimbWords,
          fkLocal, dn, bn, nodup, wrapped, an, target, pass⟩ := flags
        subst hdFkEq
        rw [← an] at ev
        have inner := CompressionIntrinsics.aliasEntry_sound_of_check wrapped ac ev
        simp only [pass, Bool.false_eq_true, ite_false, target] at inner
        have field := TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
        have kern := KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks kernel
        have ioW := WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check blake) io
        have hWrap := hasFnChecked _ wr
        rw [show (DirectEntryOrd.directWrapper e.bridgeName e.rejected e.slots i).name =
          Lower.entryName i from rfl] at hWrap
        obtain ⟨bss, vs, hm, extW, vlen, rel, accepted⟩ :=
          DirectEntryOrd.directWrapper_sound field ioW (hasFnChecked _ rb) (hasFnChecked _ rk)
            (hasFnChecked _ rs) nodup hWrap inner
        have hBridge := hasFnChecked _ br
        have bridgeParams : (directBridgeFixedFn e fk dLay.core root).params.map Prod.fst =
            DirectEntryOrd.digestNames ++ e.slots.map Prod.fst := by
          simp [directBridgeFixedFn, List.map_map, Function.comp_def]
        rw [bridgeParams] at hBridge
        obtain ⟨wFkNil, sd, cd, mid, extB, hoFk, hFkShape, hsd, hcd, call⟩ :=
          directBridgeFixed_sound fk dLay.core root fkLocal dn field kern ioW
            (hasFnChecked _ word) nodup hBridge vlen accepted
        have relMid := rel.imp (fun _ _ hv => hv.mono extB)
        have relIn := relMid.imp (fun _ _ hv => DirectEntryOrd.slotBytes_input limbs bn hv)
        have bssLen : bss.length = e.slots.length := rel.length_eq.trans vlen
        have bounds : ∀ bs ∈ bss, bs.length < 2 ^ 32 := fun bs mem =>
          let ⟨_, hv⟩ := DirectEntryOrd.forall₂_left rel bs mem; hv.2.2
        have vsHo : ∀ v ∈ vs, HeapOrdered.HeapOrdered mid mid.length v := fun v mem =>
          let ⟨_, hv⟩ := DirectEntryOrd.forall₂_right relMid v mem; hv.2.1
        have ords : ∀ v ∈ vs, HeapOrdered.SpineOrd mid mid.length v := fun v mem =>
          let ⟨_, hv⟩ := DirectEntryOrd.forall₂_right relIn v mem; hv.2
        have spec' := layoutForFixed_spec lay hBoxB hBoxT limbs
        have rootOk := fixedRootArgsOk spec' vlen hoFk hsd hcd ords
        cases selected : I.fun? root with
        | none => simp [fixedInputsOk, selected] at inputs
        | some fd =>
          obtain ⟨ns, nc, ps, pc, hInputs⟩ := fixedInputs_sound selected inputs vlen hsd hcd
            (relIn.imp fun _ _ hv => hv.1)
          obtain ⟨hNilVo, hNilBtvr⟩ := fixedKeyNil_btvr_valOk hSchema hFkEnum hFkPtr hFkNilCtor hFkShape
          obtain ⟨hNilReps, hNilVals⟩ := hInputs mid (.ctor S.layout.cFkNil []) wFkNil
            (.refl mid) hNilBtvr hNilVo
          exact ⟨root, fd, fk, dLay, slot, b, ns, nc, bss, wFkNil, sd, cd, vs, mid,
            rfl, selected, size, ret, lay, desc, hFkEnum, hFkPtr,
            extW.trans extB, bssLen, vlen, bounds, ps, pc,
            hoFk, inputDigest_heapOrdered hNoLimbWords hsd, inputDigest_heapOrdered hNoLimbWords hcd,
            vsHo, hNilReps, hNilVals, hInputs, call, rootOk⟩

/-! ### 7b. Source Alignment for `encodeFirFixedKeyBox` and Split Arguments -/

/-- Source-level `Src.CId`s corresponding to every constructor in `FixedKeyCtorLayout`. -/
structure FixedKeySrcCtors where
  cFkNil : IxCC.Src.CId
  cFkBox : IxCC.Src.CId
  cFkData : IxCC.Src.CId
  cNatNil : IxCC.Src.CId
  cNatCons : IxCC.Src.CId
  cNodeNil : IxCC.Src.CId
  cNodeCons : IxCC.Src.CId
  cNodes : List IxCC.Src.CId
  cLkNil : IxCC.Src.CId
  cLkCons : IxCC.Src.CId
  cLkRow : IxCC.Src.CId
  cCircNil : IxCC.Src.CId
  cCircCons : IxCC.Src.CId
  cCircRow : IxCC.Src.CId
  cU64Nil : IxCC.Src.CId
  cU64Cons : IxCC.Src.CId
  cU64Bytes : IxCC.Src.CId
  deriving Repr, Inhabited

/-- Check that `c` equals `StructuredEntry.ctorInfoAt P idx` and matches source constructor `cid`
of arity `nf` through `Src → Lam → Anf → Fir`. -/
def checkCtorSrcAlign (front : IxCC.Recheck.FrontFir) (P : Program) (cid : IxCC.Src.CId)
    (idx nf : Nat) (c : CtorInfo) : Bool :=
  (c == StructuredEntry.ctorInfoAt P idx) &&
  RecursiveFirInput.ctorMatchesStructured front P cid idx nf

/-- Decidable check aligning all constructors of `FixedKeySchema` with `FixedKeySrcCtors`. -/
def checkFixedKeySrcCtors (front : IxCC.Recheck.FrontFir) (P : Program)
    (S : FixedKeySchema) (sc : FixedKeySrcCtors) : Bool :=
  let L := S.layout
  checkCtorSrcAlign front P sc.cFkNil S.fkNilIdx.2 0 L.cFkNil &&
  checkCtorSrcAlign front P sc.cFkBox S.fkBoxIdx.2 (if L.boxHasRest then 2 else 1) L.cFkBox &&
  checkCtorSrcAlign front P sc.cFkData S.fkDataIdx.2 9 L.cFkData &&
  checkCtorSrcAlign front P sc.cNatNil S.natNilIdx.2 0 L.cNatNil &&
  checkCtorSrcAlign front P sc.cNatCons S.natConsIdx.2 2 L.cNatCons &&
  checkCtorSrcAlign front P sc.cNodeNil S.nodeNilIdx.2 0 L.cNodeNil &&
  checkCtorSrcAlign front P sc.cNodeCons S.nodeConsIdx.2 2 L.cNodeCons &&
  (sc.cNodes.length == 10) && (S.nodeCtorIdxs.length == 10) && (L.cNodes.length == 10) &&
  (List.range 10).all (fun tag =>
    match sysNodeCtorArity tag, sc.cNodes[tag]?, S.nodeCtorIdxs[tag]?, L.cNodes[tag]? with
    | some ar, some cid, some ciIdx, some cNode => checkCtorSrcAlign front P cid ciIdx.2 ar cNode
    | _, _, _, _ => false) &&
  checkCtorSrcAlign front P sc.cLkNil S.lkNilIdx.2 0 L.cLkNil &&
  checkCtorSrcAlign front P sc.cLkCons S.lkConsIdx.2 2 L.cLkCons &&
  checkCtorSrcAlign front P sc.cLkRow S.lkRowIdx.2 3 L.cLkRow &&
  checkCtorSrcAlign front P sc.cCircNil S.circNilIdx.2 0 L.cCircNil &&
  checkCtorSrcAlign front P sc.cCircCons S.circConsIdx.2 2 L.cCircCons &&
  checkCtorSrcAlign front P sc.cCircRow S.circRowIdx.2 13 L.cCircRow &&
  checkCtorSrcAlign front P sc.cU64Nil S.u64NilIdx.2 0 L.cU64Nil &&
  checkCtorSrcAlign front P sc.cU64Cons S.u64ConsIdx.2 2 L.cU64Cons &&
  checkCtorSrcAlign front P sc.cU64Bytes S.u64BytesIdx.2 8 L.cU64Bytes

private theorem structuredVal_of_align {front : IxCC.Recheck.FrontFir} {P : Program}
    {cid : IxCC.Src.CId} {idx nf : Nat} {c : CtorInfo}
    (h : checkCtorSrcAlign front P cid idx nf c = true)
    {svs : List IxCC.Src.Value} {fvs : List Val}
    (hargs : IxCC.Recheck.StructuredArgs front svs fvs) (hlen : svs.length = nf) :
    IxCC.Recheck.StructuredVal front (.con cid [] [] svs) (.ctor c fvs) := by
  simp only [checkCtorSrcAlign, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1]
  exact RecursiveFirInput.structuredVal_con_of_matches h.2 [] [] hargs hlen

private theorem encodeFirList_aligned {front : IxCC.Recheck.FrontFir} {P : Program}
    {cidNil cidCons : IxCC.Src.CId} {idxNil idxCons : Nat} {cNil cCons : CtorInfo}
    (hNil : checkCtorSrcAlign front P cidNil idxNil 0 cNil = true)
    (hCons : checkCtorSrcAlign front P cidCons idxCons 2 cCons = true) :
    ∀ {elems : List Val},
      (∀ v ∈ elems, ∃ sv, IxCC.Recheck.StructuredVal front sv v) →
      ∃ sv, IxCC.Recheck.StructuredVal front sv (encodeFirList cNil cCons elems)
  | [], _ =>
    ⟨.con cidNil [] [] [], structuredVal_of_align hNil (.nil front) rfl⟩
  | v :: rest, hall => by
    obtain ⟨sv, hsv⟩ := hall v List.mem_cons_self
    obtain ⟨svRest, hsvRest⟩ := encodeFirList_aligned hNil hCons
      (fun u hu => hall u (List.mem_cons_of_mem _ hu))
    exact ⟨.con cidCons [] [] [sv, svRest],
      structuredVal_of_align hCons (.cons hsv (.cons hsvRest (.nil front))) rfl⟩

private theorem encodeFirRowStruct_aligned {front : IxCC.Recheck.FrontFir} {P : Program}
    {cid : IxCC.Src.CId} {idx nf : Nat} {c : CtorInfo}
    (hRow : checkCtorSrcAlign front P cid idx nf c = true)
    {row : List Nat} (hlen : row.length = nf) :
    ∃ sv, IxCC.Recheck.StructuredVal front sv (encodeFirRowStruct c row) :=
  ⟨.con cid [] [] (row.map IxCC.Src.Value.lit),
    structuredVal_of_align hRow (.ofNats front row) (by simpa using hlen)⟩

private theorem fixedKeyBox_aligned {front : IxCC.Recheck.FrontFir} {P : Program}
    {S : FixedKeySchema} {sc : FixedKeySrcCtors} {tbl : FlatFixedTables}
    (hwf : tbl.isWellFormed = true)
    (hSrc : checkFixedKeySrcCtors front P S sc = true) :
    ∃ srcFk, IxCC.Recheck.StructuredVal front srcFk (encodeFirFixedKeyBox S.layout tbl) := by
  unfold checkFixedKeySrcCtors at hSrc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hSrc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFkNil, hFkBox⟩, hFkData⟩, hNatNil⟩, hNatCons⟩, hNodeNil⟩, hNodeCons⟩,
    hScNodesLen⟩, hIdxNodesLen⟩, hCNodesLen⟩, hNodesAll⟩, hLkNil⟩, hLkCons⟩, hLkRow⟩,
    hCircNil⟩, hCircCons⟩, hCircRow⟩, hU64Nil⟩, hU64Cons⟩, hU64Bytes⟩ := hSrc
  unfold FlatFixedTables.isWellFormed at hwf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    and_assoc] at hwf
  obtain ⟨_, _, _, hNodesRows, hNodesTag, _, _, _, hLkRows, _, hCircRows, _, _, hTlimbRows,
    _, _, hPrepRows, _, _, _, _⟩ := hwf
  have hNatList : ∀ (xs : List Nat),
      ∃ sv, IxCC.Recheck.StructuredVal front sv
        (encodeFirList S.layout.cNatNil S.layout.cNatCons (xs.map fun v => .lit (.nat v))) :=
    fun xs => encodeFirList_aligned hNatNil hNatCons fun v hv => by
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hv
      exact ⟨.lit n, IxCC.Recheck.StructuredVal.nat front n⟩
  obtain ⟨svMeta, hMeta⟩ := hNatList tbl.metaVals
  obtain ⟨svIds, hIds⟩ := hNatList tbl.ids
  obtain ⟨svWt, hWt⟩ := hNatList tbl.weights
  obtain ⟨svRom, hRom⟩ := hNatList tbl.romWidths
  obtain ⟨svNodes, hNodes⟩ := encodeFirList_aligned hNodeNil hNodeCons (elems := tbl.nodes.map (encodeFirSysNode S.layout.cNodes)) fun v hv => by
    obtain ⟨row, hrMem, rfl⟩ := List.mem_map.mp hv
    have hrLen : row.length = 4 := (hNodesRows row hrMem).1
    have htagLt : row.getD 0 10 < 10 := hNodesTag row hrMem
    cases row with
    | nil => simp at hrLen
    | cons tag rrest =>
      simp only [List.getD_cons_zero] at htagLt
      have htagSpec := hNodesAll tag (List.mem_range.mpr htagLt)
      have htagSc : tag < sc.cNodes.length := by omega
      have htagIdx : tag < S.nodeCtorIdxs.length := by omega
      have htagC : tag < S.layout.cNodes.length := by omega
      cases har : sysNodeCtorArity tag with
      | none =>
        match tag, htagLt with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
          simp [sysNodeCtorArity] at har
      | some ar =>
        have harLe : ar ≤ 3 := by
          match tag, htagLt with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
            simp [sysNodeCtorArity] at har; omega
        have hscGet : sc.cNodes[tag]? = some sc.cNodes[tag] := List.getElem?_eq_getElem htagSc
        have hidxGet : S.nodeCtorIdxs[tag]? = some S.nodeCtorIdxs[tag] := List.getElem?_eq_getElem htagIdx
        have hcGet : S.layout.cNodes[tag]? = some S.layout.cNodes[tag] := List.getElem?_eq_getElem htagC
        simp only [har, hscGet, hidxGet, hcGet] at htagSpec
        have hEncEq : encodeFirSysNode S.layout.cNodes (tag :: rrest) =
            .ctor S.layout.cNodes[tag] ((rrest.take ar).map fun x => .lit (.nat x)) := by
          simp [encodeFirSysNode, har, hcGet]
        rw [hEncEq]
        have hTakeLen : (rrest.take ar).length = ar := by simp only [List.length_cons] at hrLen; simp; omega
        exact ⟨.con sc.cNodes[tag] [] [] ((rrest.take ar).map IxCC.Src.Value.lit),
          structuredVal_of_align htagSpec (.ofNats front _) (by simpa using hTakeLen)⟩
  obtain ⟨svLks, hLks⟩ := encodeFirList_aligned hLkNil hLkCons
      (elems := tbl.lookups.map (encodeFirRowStruct S.layout.cLkRow)) fun v hv => by
    obtain ⟨row, hrMem, rfl⟩ := List.mem_map.mp hv
    exact encodeFirRowStruct_aligned hLkRow (hLkRows row hrMem).1
  obtain ⟨svCircs, hCircs⟩ := encodeFirList_aligned hCircNil hCircCons
      (elems := tbl.circuits.map (encodeFirRowStruct S.layout.cCircRow)) fun v hv => by
    obtain ⟨row, hrMem, rfl⟩ := List.mem_map.mp hv
    exact encodeFirRowStruct_aligned hCircRow (hCircRows row hrMem).1
  obtain ⟨svTlimbs, hTlimbs⟩ := encodeFirList_aligned hU64Nil hU64Cons
      (elems := tbl.tlimbs.map (encodeFirRowStruct S.layout.cU64Bytes)) fun v hv => by
    obtain ⟨row, hrMem, rfl⟩ := List.mem_map.mp hv
    exact encodeFirRowStruct_aligned hU64Bytes (hTlimbRows row hrMem).1
  obtain ⟨svPrep, hPrep⟩ := encodeFirList_aligned hU64Nil hU64Cons
      (elems := tbl.prepCap.map (encodeFirRowStruct S.layout.cU64Bytes)) fun v hv => by
    obtain ⟨row, hrMem, rfl⟩ := List.mem_map.mp hv
    exact encodeFirRowStruct_aligned hU64Bytes (hPrepRows row hrMem).1
  have hDataVal : IxCC.Recheck.StructuredVal front
      (.con sc.cFkData [] [] [svMeta, svNodes, svIds, svLks, svCircs, svTlimbs, svPrep, svWt, svRom])
      (.ctor S.layout.cFkData (encodeFirFixedKeyDataFields S.layout tbl)) :=
    structuredVal_of_align hFkData
      (.cons hMeta (.cons hNodes (.cons hIds (.cons hLks (.cons hCircs
        (.cons hTlimbs (.cons hPrep (.cons hWt (.cons hRom (.nil front)))))))))) rfl
  unfold encodeFirFixedKeyBox
  cases hbr : S.layout.boxHasRest with
  | false =>
    simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hFkBox ⊢
    exact ⟨_, structuredVal_of_align hFkBox (.cons hDataVal (.nil front)) rfl⟩
  | true =>
    simp only [hbr, ↓reduceIte] at hFkBox ⊢
    have hNilVal : IxCC.Recheck.StructuredVal front (.con sc.cFkNil [] [] []) (.ctor S.layout.cFkNil []) :=
      structuredVal_of_align hFkNil (.nil front) rfl
    exact ⟨_, structuredVal_of_align hFkBox (.cons hDataVal (.cons hNilVal (.nil front))) rfl⟩

private theorem fixedSplitBytes_aligned {front : IxCC.Recheck.FrontFir} {P : Program}
    {b : RecursiveFirInput.BytesLayout} {keys : RecursiveFirInput.SourceCtors}
    (hn : RecursiveFirInput.ctorMatchesStructured front P keys.nil b.list.idxNil 0 = true)
    (hc : RecursiveFirInput.ctorMatchesStructured front P keys.cons b.list.idxCons 2 = true) :
    ∀ (bss : List (List UInt8)),
      IxCC.Recheck.StructuredArgs front (bss.map (RecursiveFirInput.srcBytes keys))
        (bss.map (StructuredEntry.encodeBytes P b.list))
  | [] => .nil front
  | bs :: rest => by
    have hOne : ∀ (xs : List UInt8),
        IxCC.Recheck.StructuredVal front (RecursiveFirInput.srcBytes keys xs)
          (StructuredEntry.encodeBytes P b.list xs) := by
      intro xs
      induction xs with
      | nil => exact RecursiveFirInput.structuredVal_con_of_matches hn [] [] (.nil front) rfl
      | cons v xs ih =>
        exact RecursiveFirInput.structuredVal_con_of_matches hc [] []
          (.cons_nat v.toNat (.cons ih (.nil front))) rfl
    exact .cons (hOne bs) (fixedSplitBytes_aligned hn hc rest)

private theorem fixedSplitArgs_aligned {front : IxCC.Recheck.FrontFir} {P : Program}
    {S : FixedKeySchema} {sc : FixedKeySrcCtors} {tbl : FlatFixedTables}
    {slot : RecursiveFirInput.CtorSlot} {b : RecursiveFirInput.BytesLayout}
    {keys : RecursiveFirInput.SourceCtors}
    (hwf : tbl.isWellFormed = true)
    (hFkSrc : checkFixedKeySrcCtors front P S sc = true)
    (hSrcLay : RecursiveFirInput.sourceLayoutOk front P slot b keys = true)
    {ns nc : List Nat} (hns : ns.length = 8) (hnc : nc.length = 8)
    (bss : List (List UInt8)) :
    ∃ srcArgs, IxCC.Recheck.StructuredArgs front srcArgs
      (encodeFirFixedKeyBox S.layout tbl :: DirectFirInput.encodeArgs P slot b ns nc bss) := by
  obtain ⟨srcFk, hFk⟩ := fixedKeyBox_aligned hwf hFkSrc
  simp only [RecursiveFirInput.sourceLayoutOk, Bool.and_eq_true] at hSrcLay
  obtain ⟨⟨hdm, hnm⟩, hcm⟩ := hSrcLay
  have hsd : IxCC.Recheck.StructuredVal front (RecursiveFirInput.srcDigest keys ns)
      (RecursiveFirInput.encodeDigest P slot ns) :=
    RecursiveFirInput.structuredVal_con_of_matches hdm [] [] (.ofNats front ns) (by simpa using hns)
  have hcd : IxCC.Recheck.StructuredVal front (RecursiveFirInput.srcDigest keys nc)
      (RecursiveFirInput.encodeDigest P slot nc) :=
    RecursiveFirInput.structuredVal_con_of_matches hdm [] [] (.ofNats front nc) (by simpa using hnc)
  exact ⟨srcFk :: RecursiveFirInput.srcDigest keys ns :: RecursiveFirInput.srcDigest keys nc ::
      bss.map (RecursiveFirInput.srcBytes keys),
    .cons hFk (.cons hsd (.cons hcd (fixedSplitBytes_aligned hnm hcm bss)))⟩

/-! ### 7c. Untrusted Witness Finders (`findFixedKeySchema`, `findFixedKeySrcCtors`, `findFixedWits`) -/

private def findProgCtorIdx? (P : Program) (k : CtorKey) : Option Nat :=
  (P.ctors.zipIdx.find? fun (e, _) => e.key == k).map Prod.snd

private def findDataCtorPair? (P : Program) (D : DataDecl CtorKey)
    (pred : CtorKey × List Shape → Bool) : Option ((Nat × Nat) × CtorInfo × List Shape) := do
  let ((k, fl), ci) ← D.ctors.zipIdx.find? fun (row, _) => pred row
  let idx ← findProgCtorIdx? P k
  return ((ci, idx), StructuredEntry.ctorInfoAt P idx, fl)

private def findListCtors? (P : Program) (cert : ShapeCert) (dList : Nat) :
    Option ((Nat × Nat) × (Nat × Nat) × CtorInfo × CtorInfo × Shape) := do
  let D ← cert.data? dList
  let (nilPair, cNil, _) ← findDataCtorPair? P D fun (_, fl) => fl.isEmpty
  let (consPair, cCons, flCons) ← findDataCtorPair? P D fun (_, fl) => fl.length == 2
  let [elemSh, .data dTail] := flCons | none
  guard (dTail == dList)
  return (nilPair, consPair, cNil, cCons, elemSh)

private def findSingleStructCtor? (P : Program) (cert : ShapeCert) (dRow : Nat) :
    Option ((Nat × Nat) × CtorInfo) := do
  let D ← cert.data? dRow
  let [(k, _)] := D.ctors | none
  let idx ← findProgCtorIdx? P k
  return ((0, idx), StructuredEntry.ctorInfoAt P idx)

/-- Untrusted search reconstructing `FixedKeySchema` by walking `cert.data?` from `dFk`. -/
def findFixedKeySchema (src : IxCC.Src.Program) (P : Program) (cert : ShapeCert)
    (dFk : Nat) : Option FixedKeySchema := do
  let DFk ← cert.data? dFk
  let (fkNilIdx, cFkNil, _) ← findDataCtorPair? P DFk fun (_, fl) => fl.isEmpty
  let (fkBoxIdx, cFkBox, flBox) ← findDataCtorPair? P DFk fun (_, fl) => !fl.isEmpty
  let (dData, boxHasRest) ← match flBox with
    | [.data dD, .data dRest] => if dRest == dFk then some (dD, true) else none
    | [.data dD] => some (dD, false)
    | _ => none
  let DData ← cert.data? dData
  let [(kData, flData)] := DData.ctors | none
  let idxData ← findProgCtorIdx? P kData
  let cFkData := StructuredEntry.ctorInfoAt P idxData
  let [.data dNatList, .data dNodeList, .data dIdsList, .data dLkList,
       .data dCircList, .data dTlimbList, .data dPrepList, .data dWtList, .data dRomList] := flData
    | none
  guard (dIdsList == dNatList && dWtList == dNatList && dRomList == dNatList &&
    dPrepList == dTlimbList)
  let (natNilIdx, natConsIdx, cNatNil, cNatCons, _) ← findListCtors? P cert dNatList
  let (nodeNilIdx, nodeConsIdx, cNodeNil, cNodeCons, nodeSh) ← findListCtors? P cert dNodeList
  let .data dNode := nodeSh | none
  let (lkNilIdx, lkConsIdx, cLkNil, cLkCons, lkSh) ← findListCtors? P cert dLkList
  let .data dLkRow := lkSh | none
  let (circNilIdx, circConsIdx, cCircNil, cCircCons, circSh) ← findListCtors? P cert dCircList
  let .data dCircRow := circSh | none
  let (u64NilIdx, u64ConsIdx, cU64Nil, cU64Cons, u64Sh) ← findListCtors? P cert dTlimbList
  let .data dU64Bytes := u64Sh | none
  let (lkRowIdx, cLkRow) ← findSingleStructCtor? P cert dLkRow
  let (circRowIdx, cCircRow) ← findSingleStructCtor? P cert dCircRow
  let (u64BytesIdx, cU64Bytes) ← findSingleStructCtor? P cert dU64Bytes
  let DNode ← cert.data? dNode
  let tagged ← DNode.ctors.zipIdx.mapM fun ((k, _), ci) => do
    let .src cid := k | none
    let some (.ctor _ _ _ cidx _ _ _) := src.decl? cid | none
    let idx ← findProgCtorIdx? P k
    return (cidx, (ci, idx), StructuredEntry.ctorInfoAt P idx)
  let nodePairs ← (List.range 10).mapM fun tag => do
    let (_, ciIdx, cNode) ← tagged.find? fun (cidx, _, _) => cidx == tag
    return (ciIdx, cNode)
  let nodeCtorIdxs := nodePairs.map Prod.fst
  let cNodes := nodePairs.map Prod.snd
  let layout : FixedKeyCtorLayout := {
    dFk, cFkNil, cFkBox, boxHasRest, cFkData,
    cNatNil, cNatCons, cNodeNil, cNodeCons, cNodes,
    cLkNil, cLkCons, cLkRow, cCircNil, cCircCons, cCircRow,
    cU64Nil, cU64Cons, cU64Bytes
  }
  return {
    layout, dData, dNatList, dNodeList, dNode, dLkList, dLkRow,
    dCircList, dCircRow, dU64List := dTlimbList, dU64Bytes,
    fkNilIdx, fkBoxIdx, fkDataIdx := (0, idxData),
    natNilIdx, natConsIdx, nodeNilIdx, nodeConsIdx, nodeCtorIdxs,
    lkNilIdx, lkConsIdx, lkRowIdx, circNilIdx, circConsIdx, circRowIdx,
    u64NilIdx, u64ConsIdx, u64BytesIdx
  }

private def srcCIdOfCtorIdx? (P : Program) (idx : Nat) : Option IxCC.Src.CId :=
  match P.ctors[idx]? with
  | some entry =>
    match entry.key with
    | .src cid => some cid
    | _ => none
  | none => none

/-- Untrusted search resolving every `Src.CId` in `FixedKeySrcCtors` directly from `P.ctors`. -/
def findFixedKeySrcCtors (P : Program) (S : FixedKeySchema) : Option FixedKeySrcCtors := do
  let cFkNil ← srcCIdOfCtorIdx? P S.fkNilIdx.2
  let cFkBox ← srcCIdOfCtorIdx? P S.fkBoxIdx.2
  let cFkData ← srcCIdOfCtorIdx? P S.fkDataIdx.2
  let cNatNil ← srcCIdOfCtorIdx? P S.natNilIdx.2
  let cNatCons ← srcCIdOfCtorIdx? P S.natConsIdx.2
  let cNodeNil ← srcCIdOfCtorIdx? P S.nodeNilIdx.2
  let cNodeCons ← srcCIdOfCtorIdx? P S.nodeConsIdx.2
  let cNodes ← S.nodeCtorIdxs.mapM fun p => srcCIdOfCtorIdx? P p.2
  let cLkNil ← srcCIdOfCtorIdx? P S.lkNilIdx.2
  let cLkCons ← srcCIdOfCtorIdx? P S.lkConsIdx.2
  let cLkRow ← srcCIdOfCtorIdx? P S.lkRowIdx.2
  let cCircNil ← srcCIdOfCtorIdx? P S.circNilIdx.2
  let cCircCons ← srcCIdOfCtorIdx? P S.circConsIdx.2
  let cCircRow ← srcCIdOfCtorIdx? P S.circRowIdx.2
  let cU64Nil ← srcCIdOfCtorIdx? P S.u64NilIdx.2
  let cU64Cons ← srcCIdOfCtorIdx? P S.u64ConsIdx.2
  let cU64Bytes ← srcCIdOfCtorIdx? P S.u64BytesIdx.2
  return {
    cFkNil, cFkBox, cFkData, cNatNil, cNatCons, cNodeNil, cNodeCons, cNodes,
    cLkNil, cLkCons, cLkRow, cCircNil, cCircCons, cCircRow,
    cU64Nil, cU64Cons, cU64Bytes
  }

private def peelCtorFromRow? : Lower.Expr → Option (String × String × Bool × List Lower.Ty)
  | .letValue (.bind _) (.index (.var "_frow") _) rest => peelCtorFromRow? rest
  | .store (.construct enumName (some []) ctorName args) =>
    let fts := args.map fun a => match a with | .index (.var "_frow") _ => .field | _ => limbsTy
    some (enumName, ctorName, true, fts)
  | .construct enumName (some []) ctorName args =>
    let fts := args.map fun a => match a with | .index (.var "_frow") _ => .field | _ => limbsTy
    some (enumName, ctorName, false, fts)
  | _ => none

private def detectFixedOpCore? : Lower.Expr → Option (FixedIxvmOp × FixedRetTarget)
  | .call qg _ [_] => do
    let op ← FixedIxvmOp.all.find? (·.qGetterName == qg)
    return (op, .scalar .field)
  | .letValue (.bind "_fv") (.call qg _ [_]) _ => do
    let op ← FixedIxvmOp.all.find? (·.qGetterName == qg)
    return (op, .scalar limbsTy)
  | .letValue (.bind "_frow") (.call qg _ [_]) (.matchValue (.index (.var "_frow") 0) arms) => do
    let op ← FixedIxvmOp.all.find? (·.qGetterName == qg)
    guard (op == .node && arms.length == 10)
    let parsed ← arms.zipIdx.mapM fun ((_, body), cidx) => do
      let (enumName, ctorName, boxed, fts) ← peelCtorFromRow? body
      return (enumName, boxed, ({ cidx, ctorName, fieldTypes := fts } : FixedNodeArm))
    let some (enumName0, boxed0, _) := parsed.head? | none
    guard (parsed.all fun (en, bx, _) => en == enumName0 && bx == boxed0)
    return (op, .node { enumName := enumName0, arms := parsed.map (·.2.2), boxed := boxed0 })
  | .letValue (.bind "_frow") (.call qg _ [_]) body => do
    let op ← FixedIxvmOp.all.find? (·.qGetterName == qg)
    let (enumName, ctorName, boxed, fts) ← peelCtorFromRow? body
    return (op, .struct { enumName, ctorName, fieldTypes := fts, boxed })
  | _ => none

mutual
private def findFirstCallInCode? : Code → Option FunId
  | .bind _ rhs rest =>
    match rhs with
    | .call g _ => some g
    | _ => findFirstCallInCode? rest
  | .tcall g _ => some g
  | .case _ alts dflt =>
    match findFirstCallInAlts? alts with
    | some g => some g
    | none =>
      match dflt with
      | some d => findFirstCallInCode? d
      | none => none
  | .jp _ _ _ body rest =>
    match findFirstCallInCode? body with
    | some g => some g
    | none => findFirstCallInCode? rest
  | .ret _ | .jmp _ _ | .trap => none
termination_by c => sizeOf c

private def findFirstCallInAlts? : List Alt → Option FunId
  | [] => none
  | .mk _ body :: rest =>
    match findFirstCallInCode? body with
    | some g => some g
    | none => findFirstCallInAlts? rest
termination_by alts => sizeOf alts
end

private def findCtorIdxsByName? (P : Program) (D : DataDecl CtorKey) (ctorName : String) :
    Option (Nat × Nat) := do
  let (entry, idx) ← P.ctors.zipIdx.find? fun (e, idx) => ctorNameOf idx e.key == ctorName
  let (_, ci) ← D.ctors.zipIdx.find? fun ((k, _), _) => k == entry.key
  return (ci, idx)

/-- Discover `FixedIxvmWit` witnesses for all compiled `fixed_ixvm.*` functions present in `fnsRun`
(untrusted search; every witness is independently checked by `checkFixedIxvmWit`). -/
def findFixedWits (l : Driver.TypedLinked) (fnsRun : List Fn) (_tbl : FlatFixedTables) :
    List FixedIxvmWit :=
  let P := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  P.funList.filterMap fun (fid, fd) => do
    let fnDef ← fnsRun.find? (·.name == funName fid)
    let [(_, _), (_, idxTy)] := fnDef.params | none
    let (idxIsLimbs, coreExpr) ←
      if idxTy == limbsTy then
        match fnDef.body with
        | .letValue (.tuple [.bind "_ok", .bind "_fidx"])
            (.call _ _ _)
            (.letValue .wildcard (.builtin _ _) inner) => some (true, inner)
        | _ => none
      else some (false, fnDef.body)
    let (op, retTarget) ← detectFixedOpCore? coreExpr
    let lookupFn ← findFirstCallInCode? fd.body
    let binding : FixedIxvmBinding := {
      funId := fid, fnName := fnDef.name, op, idxIsLimbs, retTarget
    }
    match retTarget with
    | .scalar _ =>
      return { binding, lookupFn }
    | .struct t => do
      let .data dOut := (cert.fn fid).ret | none
      let D ← cert.data? dOut
      let (ci, idx) ← findCtorIdxsByName? P D t.ctorName
      return { binding, lookupFn, outDataId := dOut, outCtorIdx := idx, outDataCtorIdx := ci }
    | .node t => do
      let .data dOut := (cert.fn fid).ret | none
      let D ← cert.data? dOut
      let pairs ← t.arms.mapM fun arm => findCtorIdxsByName? P D arm.ctorName
      return { binding, lookupFn, outDataId := dOut, nodeCtorIdxs := pairs }

/-! ### 7d. Certified Entry Gate (`checkFixedSplitCertified` & Soundness Theorem) -/

/-- Check that `root` appears in `fns` with `1 + 2 + nSlots` parameters whose parameter 0 has
type `fkTy` and all remaining parameters have type `≠ fkTy`. -/
def checkRootFkSignature (fns : List Fn) (root : FunId) (fkTy : Lower.Ty) (nSlots : Nat) : Bool :=
  match fns.find? (·.name == funName root) with
  | none => false
  | some g =>
    (g.params.length == 1 + 2 + nSlots) &&
    match g.params with
    | p0 :: rest => (p0.2 == fkTy) && rest.all (fun p => p.2 != fkTy)
    | [] => false

private theorem evalFn_root_replace_fk {world : World GLF} {fns : List Fn} {root : FunId}
    {fkTy : Lower.Ty} {nSlots : Nat} {mid boxCells h1' : Heap GLF}
    {wFkNil wFkBox sd cd : SourceValue GLF} {vs : List (SourceValue GLF)}
    (hMap : WorldMapAddrOk world)
    (hHasFns : InlineFuseProof.WorldHasFns world fns)
    (hPrep : WorldPreparedFnsOk world fns fkTy wFkBox)
    (hNoFk : checkProgramNoFkUse fns fkTy = true)
    (hSig : checkRootFkSignature fns root fkTy nSlots = true)
    (hvsLen : vs.length = nSlots)
    (hoSd : HeapOrdered.HeapOrdered mid mid.length sd)
    (hoCd : HeapOrdered.HeapOrdered mid mid.length cd)
    (hoVs : ∀ v ∈ vs, HeapOrdered.HeapOrdered mid mid.length v)
    (ev : EvalFn world (qualified (funName root)) (wFkNil :: sd :: cd :: vs) mid (.field 1) h1') :
    ∃ hBig', EvalFn world (qualified (funName root)) (wFkBox :: sd :: cd :: vs)
      (mid ++ boxCells) (.field 1) hBig' := by
  unfold checkRootFkSignature at hSig
  cases hf : fns.find? (·.name == funName root) with
  | none => simp [hf] at hSig
  | some g =>
    simp only [hf, Bool.and_eq_true, beq_iff_eq] at hSig
    obtain ⟨hgLen, hgRest⟩ := hSig
    have hgMem : g ∈ fns := List.mem_of_find?_eq_some hf
    have hgNm : g.name = funName root := beq_iff_eq.mp (by simpa using List.find?_some hf)
    cases hgp : g.params with
    | nil => simp [hgp] at hgRest
    | cons p0 pRest =>
      simp only [hgp, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hgRest
      obtain ⟨hp0Ty, hpRestNe⟩ := hgRest
      have hlen1 : (wFkNil :: sd :: cd :: vs).length = g.params.length := by
        simp [hgLen, hvsLen]; omega
      have hlen2 : (wFkBox :: sd :: cd :: vs).length = g.params.length := by
        simp [hgLen, hvsLen]; omega
      have hArgsRel : ∀ (i : Nat) (a1 a2 : SourceValue GLF) (p : String × Lower.Ty),
          (wFkNil :: sd :: cd :: vs)[i]? = some a1 →
          (wFkBox :: sd :: cd :: vs)[i]? = some a2 →
          g.params[i]? = some p →
          (p.2 = fkTy → a2 = wFkBox) ∧
          (p.2 ≠ fkTy → HeapOrdered.HeapOrdered mid mid.length a1 ∧
            a2 = a1.mapAddress (shiftGe mid.length boxCells.length)) := by
        intro i a1 a2 p ha1 ha2 hgpI
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha1 ha2
          rw [hgp, List.getElem?_cons_zero, Option.some.injEq] at hgpI
          subst ha1; subst ha2; subst hgpI
          exact ⟨fun _ => rfl, fun hne => absurd hp0Ty hne⟩
        | succ i' =>
          rw [hgp, List.getElem?_cons_succ] at hgpI
          have hpNe : p.2 ≠ fkTy := hpRestNe p (List.mem_of_getElem? hgpI)
          simp only [List.getElem?_cons_succ] at ha1 ha2
          have haEq : a1 = a2 := by rw [ha1] at ha2; exact Option.some.inj ha2
          subst haEq
          have hoA : HeapOrdered.HeapOrdered mid mid.length a1 := by
            cases i' with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha1
              subst ha1; exact hoSd
            | succ i'' =>
              cases i'' with
              | zero =>
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha1
                subst ha1; exact hoCd
              | succ k =>
                simp only [List.getElem?_cons_succ] at ha1
                exact hoVs a1 (List.mem_of_getElem? ha1)
          exact ⟨fun hty => absurd hty hpNe,
            fun _ => ⟨hoA, (mapAddress_shiftGe_of_heapOrdered_le hoA (Nat.le_refl _)).symm⟩⟩
      rw [← hgNm] at ev
      obtain ⟨h2', _, _, ev2⟩ := evalFn_replace_opaque_ptr hMap hHasFns hPrep hNoFk hgMem
        hlen1 hlen2 hArgsRel ev
      rw [hgNm] at ev2
      exact ⟨h2', by simpa [Value.mapAddress] using ev2⟩

private def diagFixedWit (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (L : FixedKeyCtorLayout) (tbl : FlatFixedTables) (fns : List Fn) (w : FixedIxvmWit) : String :=
  let fast := bigFast P cert
  let accF := checkFkAccessorFir P w.binding.funId w.lookupFn L.cFkBox.key L.cFkData.key (opFieldIdx w.binding.op) false
  let lookF := checkListLookupFir P w.lookupFn (L.opListCons w.binding.op).key false
  let accT := checkFkAccessorFir P w.binding.funId w.lookupFn L.cFkBox.key L.cFkData.key (opFieldIdx w.binding.op) true
  let lookT := checkListLookupFir P w.lookupFn (L.opListCons w.binding.op).key true
  let retOk := checkFixedRetTarget P cert plan L tbl w
  let paramOk := match P.fun? w.binding.funId with
    | some fd => match fd.params with
      | [(pFk, _), (pIdx, _)] =>
        isFkVar cert L.dFk w.binding.funId pFk &&
        let rIdx := BigNatWholeProof.varBigRep cert plan fast w.binding.funId pIdx
        if w.binding.idxIsLimbs then rIdx == BigRep.bigNat else rIdx.isFieldNat
      | _ => false
    | none => false
  let fnOk := match fns.find? (·.name == w.binding.fnName) with
    | some fnDef => match fnDef.params with
      | [(fkVar, _), (idxVar, _)] =>
        (fkVar != idxVar) && (idxVar != "_fv") && (idxVar != "_frow") &&
        (idxVar != "_ok") && (idxVar != "_fidx") &&
        (fnDef.body == fixedIxvmOpBody w.binding idxVar)
      | _ => false
    | none => false
  s!"{w.binding.fnName}({w.binding.op.intrinsicName},lfn=f{w.lookupFn}:accF={accF},lookF={lookF},accT={accT},lookT={lookT},ret={retOk},param={paramOk},fn={fnOk})"

private def finishChecks (checks : List (String × Bool)) (diag : Unit → String := fun _ => "") :
    Except String Unit :=
  if checks.all (·.2) then .ok ()
  else .error s!"fixed-split gate: failed checks {(checks.filter (!·.2)).map (·.1)}{diag ()}"

/-- Core decidable gate checks for `AggrSplitFixed` given explicit witnesses
`(S, fixedWits, fkSrc, ctors)`. -/
def checkFixedSplitCertifiedCore
    (l : Driver.TypedLinked) (front : Driver.Front)
    (opts : CertifiedPassChain.CertifiedBuildOptions) (fuelEraseMin : Nat)
    (tbl : FlatFixedTables)
    (c? : Option CertifiedEntryFused.FusedChainExcept)
    (fl? : Option CertifiedEntryFused.FieldLowerChain)
    (limbs : List (FunId × String))
    (b3Wits : List CertifiedBlake3MmcsBinding.B3WitM)
    (S : FixedKeySchema) (fixedWits : List FixedIxvmWit)
    (fkSrc : FixedKeySrcCtors) (ctors : RecursiveFirInput.SourceCtors) : Except String Unit :=
  let s := l.prepared.environment.source
  let P4 := l.firWork
  let internal := StructuredEntry.functionsOnly P4
  let cert := l.lowered.cert
  let e := fixedSplitDirectEntry
  let entry := AggrStreamABI.Entry.envelopeSplitFixed.publicName
  match front.levels.src.roots[0]? with
  | none => .error "fixed-split gate: source root 0 is missing"
  | some _ =>
  match front.levels.fir.exports[0]? with
  | none => .error "fixed-split gate: FIR export 0 is missing"
  | some root =>
  match CertifiedEntryGate.entryBigLowering l with
  | .error err => .error s!"fixed-split gate: BigNat lowering failed: {err}"
  | .ok (lp, plan) =>
  match l.aliasSpec? with
  | none => .error "fixed-split gate: missing public alias wrapper"
  | some spec =>
  match AggrStreamABI.layoutForFixed l.lowered.program root e.slots.length with
  | .error err => .error s!"fixed-split gate: layoutForFixed failed: {err}"
  | .ok (fk, dLay) =>
  match resolveFixedLayouts internal cert root fk dLay.core with
  | none => .error "fixed-split gate: resolveFixedLayouts failed"
  | some (_, slot, b) =>
    let fkTy : Lower.Ty :=
      if fk.isPtr then .ptr (.named fk.enumName []) else .named fk.enumName []
    let otherBindings := limbs ++ CertifiedBlake3MmcsBinding.b3MAllBindings b3Wits
    let boundFids := otherBindings.map Prod.fst ++ fixedWits.map (·.binding.funId)
    let needsGlDec := fixedWits.any (·.binding.idxIsLimbs)
    let commonChecks : List (String × Bool) := [
      ("firChain", CertifiedEntryGate.checkFirChain front.levels.fir l.fuelErase.program
        l.firDead l.firPoly l.firSplit l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf),
      ("deadJpErase", CertifiedEntryGate.checkDeadJp l.firSplit l.firBase),
      ("constFold", CertifiedEntryGate.checkConstFoldStep l.firBase P4 cert opts.constFold),
      ("constFoldFuelSlack", decide (ConstFoldProof.constFoldFuelSlack opts.constFold ≤ fuelEraseMin)),
      ("rootRetained", (l.fuelErase.plan.get? root).isNone),
      ("rootExportedWork", decide (P4.exports[0]? = some root)),
      ("certifiedLinked", CertifiedPassChain.checkCertifiedLinked { l with bigNatPlan := plan } opts
        internal cert),
      ("directEntryFixed", directEntryFixedOk P4 cert plan 0 l.lowered.program s spec e entry S),
      ("kernelPrimWorld", KernelPrimSpec.checkKernelPrimWorld s),
      ("blake3World", Blake3Spec.checkBlake3World s),
      ("ixvmIOFunctions", WitnessIO.checkIxvmIOFunctions s),
      ("nativeGlBytes", NativeGlBytesProof.checkAgreement s 2),
      ("fixedIxvmWorld", FixedIxvmLink.checkFixedIxvmWorld s tbl),
      ("fixedKeySchema", checkFixedKeySchema internal cert plan S tbl),
      ("programFkParametric", checkProgramFk internal cert S.layout.dFk),
      ("rootFkOnlyZero", match internal.fun? root with
        | some fd => ((fd.params.map Prod.fst).drop 1).all (fun p => !isFkVar cert S.layout.dFk root p)
        | none => false),
      ("glDecodePrim", !needsGlDec || GuardedGlMul.checkGlDecodePrim s),
      ("fixedKeySrcAlign", checkFixedKeySrcCtors front.levels internal S fkSrc),
      ("digestBytesSrcAlign", RecursiveFirInput.sourceLayoutOk front.levels internal slot b ctors)
    ]
    let modeChecks : List (String × Bool) :=
      match c?, fl? with
      | some c, _ => [
          ("fusedU32Aug", CertifiedEntryFused.checkFusedU32Aug s c),
          ("fusedChainAug", CertifiedEntryFused.checkFusedChainAug s l.lowered.program c root),
          ("fusedBigWorld", CertifiedEntryFused.checkFieldLowerBigWorld s lp plan c.skip c.fnsRun boundFids),
          ("skipDisjointBytes", NativeGlBytesProof.byteNames.all (fun nm => !c.skip.contains nm)),
          ("guardedLimbs", CertifiedEntryLimbs.checkGuardedLimbBindingsOn l c.skip c.fnsRun limbs 2),
          ("blake3Bindings", CertifiedBlake3MmcsBinding.checkB3MAllBindingsOn l c.skip c.fnsRun b3Wits),
          ("fixedWits", fixedWits.all (checkFixedIxvmWit internal cert plan S.layout tbl c.fnsRun)),
          ("noFkUse", checkProgramNoFkUse c.fnsRun fkTy),
          ("rootFkSig", checkRootFkSignature c.fnsRun root fkTy e.slots.length)
        ]
      | none, some fl => [
          ("fieldLowerChain", CertifiedEntryFused.checkFieldLowerChain s fl),
          ("fieldLowerBigWorld", CertifiedEntryFused.checkFieldLowerBigWorld s lp plan fl.skip fl.fnsRun boundFids),
          ("skipDisjointBytes", NativeGlBytesProof.byteNames.all (fun nm => !fl.skip.contains nm)),
          ("guardedLimbs", CertifiedEntryLimbs.checkGuardedLimbBindingsOn l fl.skip fl.fnsRun limbs 2),
          ("blake3Bindings", CertifiedBlake3MmcsBinding.checkB3MAllBindingsOn l fl.skip fl.fnsRun b3Wits),
          ("fixedWits", fixedWits.all (checkFixedIxvmWit internal cert plan S.layout tbl fl.fnsRun)),
          ("noFkUse", checkProgramNoFkUse fl.fnsRun fkTy),
          ("rootFkSig", checkRootFkSignature fl.fnsRun root fkTy e.slots.length)
        ]
      | none, none =>
        let fns := l.lowered.program.functions
        [
          ("unfusedBigWorld", CertifiedBuild.checkUnfusedBigLoweredWorld s lp plan boundFids),
          ("unfusedFkPtr", fk.isPtr),
          ("unfusedFnsInWorld", fns.all (checkFnTypedSource s)),
          ("guardedLimbs", CertifiedEntryLimbs.checkGuardedLimbBindings l s limbs 2),
          ("blake3Bindings", CertifiedGuardedBlake3.checkBlake l b3Wits),
          ("fixedWits", fixedWits.all (checkFixedIxvmWit internal cert plan S.layout tbl fns)),
          ("noFkUse", checkProgramNoFkUse fns fkTy),
          ("rootFkSig", checkRootFkSignature fns root fkTy e.slots.length)
        ]
    let checks := commonChecks ++ modeChecks
    let fnsDiag := match c?, fl? with
      | some c, _ => c.fnsRun
      | none, some fl => fl.fnsRun
      | none, none => l.lowered.program.functions
    finishChecks checks fun _ =>
      let bad := fixedWits.filter (!checkFixedIxvmWit internal cert plan S.layout tbl fnsDiag ·)
      if bad.isEmpty then ""
      else s!" (badFixedWits: {bad.map (diagFixedWit internal cert plan S.layout tbl fnsDiag)})"

private theorem finishChecks_ok {checks : List (String × Bool)} {diag : Unit → String}
    (h : finishChecks checks diag = .ok ()) : checks.all (·.2) = true := by
  unfold finishChecks at h
  cases hc : checks.all (·.2) with
  | false => simp [hc] at h
  | true => rfl

/-- **Certified entry gate for `--aggr-split-fixed-entry --certified-build`**.

Discovers the `FixedKeySchema`, `FixedKeySrcCtors`, `SourceCtors`, and `FixedIxvmWit` witnesses
from `(l, front, tbl, c?, fl?)`, then delegates to `checkFixedSplitCertifiedCore`. -/
def checkFixedSplitCertified
    (l : Driver.TypedLinked) (front : Driver.Front)
    (opts : CertifiedPassChain.CertifiedBuildOptions) (fuelEraseMin : Nat)
    (tbl : FixedIxvmLink.FlatFixedTables)
    (c? : Option CertifiedEntryFused.FusedChainExcept)
    (fl? : Option CertifiedEntryFused.FieldLowerChain)
    (limbs : List (Fir.FunId × String))
    (b3Wits : List CertifiedBlake3MmcsBinding.B3WitM) : Except String String := do
  let internal := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let some root := front.levels.fir.exports[0]?
    | throw "fixed-split gate: FIR export 0 is missing"
  let (fk, dLay) ← AggrStreamABI.layoutForFixed l.lowered.program root
    fixedSplitDirectEntry.slots.length
  let some (dFk, _, _) := resolveFixedLayouts internal cert root fk dLay.core
    | throw "fixed-split gate: resolveFixedLayouts failed"
  let some S := findFixedKeySchema front.levels.src internal cert dFk
    | throw "fixed-split gate: could not reconstruct FixedKeySchema"
  let some fkSrc := findFixedKeySrcCtors internal S
    | throw "fixed-split gate: could not reconstruct FixedKeySrcCtors"
  let some ctors := RecursiveFirInput.sourceCtors? front.input.env front.levels.src
    | throw "fixed-split gate: could not locate StarkWire source constructors"
  let fnsBig := match c?, fl? with
    | some c, _ => c.fnsRun
    | none, some fl => fl.fnsRun
    | none, none => l.lowered.program.functions
  let fixedWits := findFixedWits l fnsBig tbl
  checkFixedSplitCertifiedCore l front opts fuelEraseMin tbl c? fl? limbs b3Wits S fixedWits fkSrc ctors
  pure s!"fixed-split certified ({fixedWits.length} fixed_ixvm bindings, {limbs.length} guarded Goldilocks, {b3Wits.length} BLAKE3)"

private theorem bool_list_all_append {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs ++ ys).all p = (xs.all p && ys.all p) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.all_cons, ih, Bool.and_assoc]

open private Lower.natDigits_no_colon from IxCCAiur.Lower

private theorem fixedSplitCertifiedCore_sound
    {l : Driver.TypedLinked} {front : Driver.Front}
    {opts : CertifiedPassChain.CertifiedBuildOptions} {fuelEraseMin : Nat}
    {tbl : FlatFixedTables}
    {c? : Option CertifiedEntryFused.FusedChainExcept}
    {fl? : Option CertifiedEntryFused.FieldLowerChain}
    {limbs : List (FunId × String)}
    {b3Wits : List CertifiedBlake3MmcsBinding.B3WitM}
    {S : FixedKeySchema} {fixedWits : List FixedIxvmWit}
    {fkSrc : FixedKeySrcCtors} {ctors : RecursiveFirInput.SourceCtors}
    (hFront : IxCC.Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (hOk : checkFixedSplitCertifiedCore l front opts fuelEraseMin tbl c? fl? limbs b3Wits
      S fixedWits fkSrc ctors = .ok ()) :
    ∃ cl : CertifiedPassChain.CertifiedGuardedEntryLinked front 0,
      cl.entry = AggrStreamABI.Entry.envelopeSplitFixed.publicName ∧
      cl.arity = 10 ∧
      cl.levels = front.levels ∧
      cl.P4 = l.firWork ∧
      cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world := by
  unfold checkFixedSplitCertifiedCore at hOk
  dsimp only at hOk
  cases hsrc : front.levels.src.roots[0]? with
  | none => simp only [hsrc] at hOk; cases hOk
  | some ar =>
  rcases ar with ⟨address, sourceId⟩
  simp only [hsrc] at hOk
  cases hexp : front.levels.fir.exports[0]? with
  | none => simp only [hexp] at hOk; cases hOk
  | some root =>
  simp only [hexp] at hOk
  cases hlow : CertifiedEntryGate.entryBigLowering l with
  | error err => simp only [hlow] at hOk; cases hOk
  | ok lpPlan =>
  rcases lpPlan with ⟨lp, plan⟩
  simp only [hlow] at hOk
  cases hspec : l.aliasSpec? with
  | none => simp only [hspec] at hOk; cases hOk
  | some spec =>
  simp only [hspec] at hOk
  cases hlay : AggrStreamABI.layoutForFixed l.lowered.program root fixedSplitDirectEntry.slots.length with
  | error err => simp only [hlay] at hOk; cases hOk
  | ok fkd =>
  rcases fkd with ⟨fk, dLay⟩
  simp only [hlay] at hOk
  cases hres : resolveFixedLayouts (StructuredEntry.functionsOnly l.firWork) l.lowered.cert
      root fk dLay.core with
  | none => simp only [hres] at hOk; cases hOk
  | some dsb =>
  rcases dsb with ⟨dFk, slot, b⟩
  simp only [hres] at hOk
  have hall := finishChecks_ok hOk
  rw [bool_list_all_append, Bool.and_eq_true] at hall
  obtain ⟨hCommon, hMode⟩ := hall
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hCommon
  obtain ⟨hFirChain, hDeadJp, hConstFold, hSlack, hRet, hExpP4, hGate, hEntry,
    hKern, hBlake, hIo, hNativeGl, hFixedWorld, hSchema, hProgFk, hRootFkZero, hGlDec, hFkSrc, hSrcLay⟩ := hCommon
  have hSlackLe : ConstFoldProof.constFoldFuelSlack opts.constFold ≤ fuelEraseMin :=
    of_decide_eq_true hSlack
  have hRetNone : l.fuelErase.plan.get? root = none := Option.isNone_iff_eq_none.mp hRet
  have hExpWork : l.firWork.exports[0]? = some root := of_decide_eq_true hExpP4
  let s := l.prepared.environment.source
  let internal := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let fkTy : Lower.Ty :=
    if fk.isPtr then .ptr (.named fk.enumName []) else .named fk.enumName []
  let otherBindings := limbs ++ CertifiedBlake3MmcsBinding.b3MAllBindings b3Wits
  let boundFids := otherBindings.map Prod.fst ++ fixedWits.map (·.binding.funId)
  let obsPred : World GLF → Program → ShapeCert → Generic.Program Nat → FunId →
      SourceValue GLF → SourceValue GLF → Heap GLF → Heap GLF → List Val → Prop :=
    fun _ P _ _ _ a c _ _ vals =>
      ∃ (ns nc : List Nat) (bss : List (List UInt8)),
        bss.length = 7 ∧
        RecursiveFirInput.PublicWords a ns ∧ RecursiveFirInput.PublicWords c nc ∧
        vals = encodeFirFixedKeyBox S.layout tbl :: DirectFirInput.encodeArgs P slot b ns nc bss
  have hFixedContractsSrc : FixedIxvmContracts s.world tbl :=
    FixedIxvmContracts.ofCheck hFixedWorld
  have hAgreeSrc : Agree s.world W (· ∈ byteNames) :=
    NativeGlBytesProof.agreement_of_check hNativeGl
  have hKernWorldSrc : KernelPrimWorld s.world :=
    KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hKern
  have hSrcAligned : ∀ {a c : SourceValue GLF} {h mid : Heap GLF} {vals : List Val},
      obsPred s.world internal cert l.lowered.program root a c h mid vals →
      ∃ srcArgs, IxCC.Recheck.StructuredArgs front.levels srcArgs vals := by
    rintro a c h mid vals ⟨ns, nc, bss, _, hpa, hpc, rfl⟩
    exact fixedSplitArgs_aligned hFixedContractsSrc.wf hFkSrc hSrcLay
      (by simpa using hpa.length_eq.symm) (by simpa using hpc.length_eq.symm) bss
  have hAllowRoot : ∀ (rest : List Val),
      (fixedKeyCallGuard (encodeFirFixedKeyBox S.layout tbl) hProgFk).allowed root
        (encodeFirFixedKeyBox S.layout tbl :: rest) := by
    intro rest fd hfd idx p hp hsh
    cases idx with
    | zero => rfl
    | succ idx' =>
      exfalso
      simp only [hfd] at hRootFkZero
      have hDrop : ((fd.params.map Prod.fst).drop 1)[idx']? = some p := by
        rw [List.getElem?_drop]; simpa [Nat.add_comm] using hp
      have hMem : p ∈ (fd.params.map Prod.fst).drop 1 := List.mem_of_getElem? hDrop
      have hNotFk := List.all_eq_true.mp hRootFkZero p hMem
      rw [hsh] at hNotFk; cases hNotFk
  let mkEntryToBig
      (wBig : World GLF) (fnsBig : List Fn)
      (hLift : CertifiedPassChain.RootLift internal cert plan l.lowered.program s.world wBig root)
      (hMap : WorldMapAddrOk wBig)
      (hHasFns : InlineFuseProof.WorldHasFns wBig fnsBig)
      (hPrep : ∀ (wFkBox : SourceValue GLF),
        fk.enumName = TypedRep.dataName S.layout.dFk →
        fk.isPtr = (bigFast internal cert).isPtrData S.layout.dFk →
        ((bigFast internal cert).isPtrData S.layout.dFk = true →
          ∃ a, wFkBox = .ptr (.enum (dataQName S.layout.dFk)) a) →
        ((bigFast internal cert).isPtrData S.layout.dFk = false →
          wFkBox.type = .enum (dataQName S.layout.dFk)) →
        WorldPreparedFnsOk wBig fnsBig fkTy wFkBox)
      (hNoFk : checkProgramNoFkUse fnsBig fkTy = true)
      (hRootSig : checkRootFkSignature fnsBig root fkTy fixedSplitDirectEntry.slots.length = true) :
      ∀ {a c : SourceValue GLF} {h h' : Heap GLF},
        EvalFn s.world AggrStreamABI.Entry.envelopeSplitFixed.publicName [a, c] h (.tuple []) h' →
        ∃ (fd : Fun) (vals : List Val) (argsBig : List (SourceValue GLF)) (mid midBig hBig' : Heap GLF),
          internal.fun? root = some fd ∧ root < internal.size ∧
          (retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
          obsPred s.world internal cert l.lowered.program root a c h mid vals ∧
          BTVRs internal cert plan (bigFast internal cert) midBig
            (paramBigReps cert plan (bigFast internal cert) root fd) vals argsBig ∧
          ValsOk cert TypedBackward.dummyEnc (cert.fn root).params vals ∧
          (fixedKeyCallGuard (encodeFirFixedKeyBox S.layout tbl) hProgFk).allowed root vals ∧
          EvalFn wBig (qualified (funName root)) argsBig midBig (.field 1) hBig' := by
    intro a c h h' ev
    obtain ⟨root', fd, fk', dLay', slot', b', ns, nc, bss, wFkNil, sd, cd, vs, mid,
      hexp', hfun, hsize, hret, hlay', hres', hFkEnum', hFkPtr', _, hbssLen, hvsLen, _, hpa, hpc,
      _, hoSd, hoCd, hoVs, hNilReps, hNilVals, hInputs, hCall, hRootOk⟩ :=
      directEntryFixedOk_goldilocks hSchema hEntry hKern hBlake hIo ev
    have hRootEq : root' = root := by
      rw [hExpWork] at hexp'; exact Option.some.inj hexp'.symm
    subst hRootEq
    have hLayEq : (fk', dLay') = (fk, dLay) := by
      rw [hlay] at hlay'; exact Except.ok.inj hlay'.symm
    rcases Prod.mk.inj hLayEq with ⟨rfl, rfl⟩
    have hResEq : (S.layout.dFk, slot', b') = (dFk, slot, b) := by
      rw [hres] at hres'; exact Option.some.inj hres'.symm
    have hSlotEq : slot' = slot := by
      have := (Prod.mk.inj hResEq).2; exact (Prod.mk.inj this).1
    have hBEq : b' = b := by
      have := (Prod.mk.inj hResEq).2; exact (Prod.mk.inj this).2
    subst slot'; subst b'
    obtain ⟨h2, hCallBigNil⟩ :=
      hLift fd (.ctor S.layout.cFkNil [] :: DirectFirInput.encodeArgs internal slot b ns nc bss)
        (wFkNil :: sd :: cd :: vs) mid h' hfun hNilReps hNilVals hRootOk hCall
    obtain ⟨hBoxVo, boxCells, wFkBox, hBoxBtvr, hBoxPtr, hBoxVal⟩ :=
      allocFirFixedKeyBox_btvr hSchema mid
    obtain ⟨hBig', hCallBigBox⟩ :=
      evalFn_root_replace_fk hMap hHasFns
        (hPrep wFkBox hFkEnum' hFkPtr' hBoxPtr hBoxVal)
        hNoFk hRootSig hvsLen hoSd hoCd hoVs hCallBigNil
    obtain ⟨hBoxReps, hBoxVals⟩ :=
      hInputs (mid ++ boxCells) (encodeFirFixedKeyBox S.layout tbl) wFkBox
        ⟨boxCells, rfl⟩ hBoxBtvr hBoxVo
    exact ⟨fd, encodeFirFixedKeyBox S.layout tbl :: DirectFirInput.encodeArgs internal slot b ns nc bss,
      wFkBox :: sd :: cd :: vs, mid, mid ++ boxCells, hBig',
      hfun, hsize, hret, ⟨ns, nc, bss, hbssLen, hpa, hpc, rfl⟩,
      hBoxReps, hBoxVals, hAllowRoot _, hCallBigBox⟩
  let mkResult
      (wBig : World GLF)
      (hBigWorld : BigNatWholeProof.BigLoweredWorld internal cert l.resolvedSched lp plan wBig boundFids)
      (hHook : ∀ maxDepth, BigNatWholeProof.GuardedBoundHookCap internal cert plan wBig boundFids
        none maxDepth (fixedKeyCallGuard (encodeFirFixedKeyBox S.layout tbl) hProgFk))
      (hEntryToBig : ∀ {a b : SourceValue GLF} {h h' : Heap GLF},
        EvalFn s.world AggrStreamABI.Entry.envelopeSplitFixed.publicName [a, b] h (.tuple []) h' →
        ∃ (fd : Fun) (vals : List Val) (argsBig : List (SourceValue GLF)) (mid midBig hBig' : Heap GLF),
          internal.fun? root = some fd ∧ root < internal.size ∧
          (retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
          obsPred s.world internal cert l.lowered.program root a b h mid vals ∧
          BTVRs internal cert plan (bigFast internal cert) midBig
            (paramBigReps cert plan (bigFast internal cert) root fd) vals argsBig ∧
          ValsOk cert TypedBackward.dummyEnc (cert.fn root).params vals ∧
          (fixedKeyCallGuard (encodeFirFixedKeyBox S.layout tbl) hProgFk).allowed root vals ∧
          EvalFn wBig (qualified (funName root)) argsBig midBig (.field 1) hBig') :
      ∃ cl : CertifiedPassChain.CertifiedGuardedEntryLinked front 0,
        cl.entry = AggrStreamABI.Entry.envelopeSplitFixed.publicName ∧
        cl.arity = 10 ∧
        cl.levels = front.levels ∧
        cl.P4 = l.firWork ∧
        cl.linked.lowered = l.lowered ∧
        cl.linked.prepared.environment.source.world = s.world :=
    ⟨{ entry := AggrStreamABI.Entry.envelopeSplitFixed.publicName
       arity := 10
       Obs := obsPred
       obsLength := fun {_ _ _ _ _ _ _ _ _ _} h => by
         rcases h with ⟨ns, nc, bss, hbsLen, _, _, rfl⟩
         simp [DirectFirInput.encodeArgs, hbsLen]
       levels := front.levels
       rechecked := hFront
       address := address
       sourceId := sourceId
       sourceRoot := hsrc
       root := root
       exported := hexp
       P1 := l.fuelErase.program
       P2 := l.firDead
       P3 := l.firPoly
       PBase := l.firSplit
       PDeadJp := l.firBase
       P4 := l.firWork
       fplan := l.fuelErase.plan
       minFuel := fuelEraseMin - ConstFoldProof.constFoldFuelSlack opts.constFold
       firMinFuel := fuelEraseMin
       isDead := l.deadIsDead
       origOf := l.polyOrigOf
       firChain := CertifiedEntryGate.firChain_of_check hFirChain
       deadJpStep := CertifiedEntryGate.deadJpStep_of_check hDeadJp
       retained := hRetNone
       exportedP4 := hExpWork
       shape := cert
       sched := l.resolvedSched
       lpBig := lp
       linked := { l with bigNatPlan := plan }
       firWorkEq := rfl
       opts := opts
       constFoldStep := CertifiedEntryGate.constFoldStep_of_check hConstFold
       hFuelSlack := (Nat.sub_add_cancel hSlackLe).le
       gate := hGate
       wBig := wBig
       boundFids := boundFids
       bigWorld := hBigWorld
       guard := fixedKeyCallGuard (encodeFirFixedKeyBox S.layout tbl) hProgFk
       guardedHook := hHook
       entryToBig := @hEntryToBig
       srcAligned := @hSrcAligned },
     rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases c? with
  | some c =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hMode
    obtain ⟨hU32, hFused, hBig, hSkipB, hLimbs, hB3, hFixedW, hNoFk, hRootSig⟩ := hMode
    have hBig' := hBig
    simp only [CertifiedEntryFused.checkFieldLowerBigWorld, Bool.and_eq_true, decide_eq_true_eq] at hBig'
    have hLib : InlineFuseDriverBridge.checkLibNoProgCallsExcept c.skip s = true := hBig'.1.1.2
    have hNd : (c.fnsRun.map (·.name)).Nodup := hBig'.1.2
    let wBig := InlineFuseDriverBridge.unfusedWorldExcept c.skip s.world c.fnsRun
    have hBigWorld := CertifiedEntryFused.bigLoweredWorld_of_checkFieldLowerBig hlow hBig
    have hLift : CertifiedPassChain.RootLift internal cert plan l.lowered.program s.world wBig root :=
      CertifiedEntryFused.rootLift_of_checkFusedChainAug hFused
        (CertifiedEntryFused.fusedObligationsAug_of_checkFusedU32Aug hU32)
    have hHasFns : InlineFuseProof.WorldHasFns wBig c.fnsRun :=
      InlineFuseProof.overlayWorld_hasFns _ hNd
    have hAgreeBig : Agree wBig W (· ∈ byteNames) :=
      GlLimbPrimProof.agree_unfusedWorldExcept (fns := c.fnsRun) hSkipB hAgreeSrc
    have hKernBig : KernelPrimContracts wBig :=
      KernelPrimSpec.KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible
        (GlLimbPrimProof.kernelPrimWorld_unfusedWorldExcept (fns := c.fnsRun) hLib hKernWorldSrc)
    have hFcBig : FixedIxvmContracts wBig tbl :=
      FixedIxvmContracts.unfusedWorldExcept hLib hFixedContractsSrc
    have hDecBig : fixedWits.any (·.binding.idxIsLimbs) = true →
        Gadgets.WorldHasFn wBig GoldilocksLimbMul.glDecodePrimName ["p"]
          GuardedGlMul.expectedGlDecodePrimBody := fun hNeed => by
      simp only [hNeed, Bool.not_true, Bool.false_or] at hGlDec
      exact GlLimbPrimProof.glDecodePrim_unfusedWorldExcept (skip := c.skip) (fns := c.fnsRun)
        (GuardedGlMul.worldHasFn_of_checkGlDecodePrim hGlDec)
    have hOther : ∀ g chip, (g, chip) ∈ otherBindings →
        BigNatChainBridge.BigBoundSoundRelative internal cert plan wBig g chip 0
          (max 1 (CertifiedBlake3MmcsBinding.b3MAllSlack b3Wits)) := by
      intro g chip hmem
      rcases List.mem_append.mp hmem with hm | hm
      · exact CertifiedEntryLimbs.boundSound_of_checkGuardedLimbBindingsOn hLimbs 0 _
          (Nat.le_max_left 1 _) lp plan hlow g chip hm
      · exact BigNatChainBridge.BigBoundSoundRelative.mono (Nat.le_refl 0) (Nat.le_max_right 1 _)
          (CertifiedBlake3MmcsBinding.boundSound_of_checkB3MAllBindingsOn hB3 lp plan hlow g chip hm)
    exact mkResult wBig hBigWorld
      (fun maxDepth => fixedIxvm_guardedBoundHookCap (maxDepth := maxDepth) hProgFk
        hAgreeBig hKernBig hFcBig hDecBig hHasFns hFixedW hOther)
      (mkEntryToBig wBig c.fnsRun hLift (worldMapAddrOk_unfusedWorldExcept c.skip s c.fnsRun) hHasFns
        (fun wFkBox _ _ _ _ => worldPreparedFnsOk_unfusedWorldExcept c.skip s fkTy wFkBox hNd)
        hNoFk hRootSig)
  | none =>
    cases fl? with
    | some fl =>
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hMode
      obtain ⟨hFl, hBig, hSkipB, hLimbs, hB3, hFixedW, hNoFk, hRootSig⟩ := hMode
      have hBig' := hBig
      simp only [CertifiedEntryFused.checkFieldLowerBigWorld, Bool.and_eq_true, decide_eq_true_eq] at hBig'
      have hLib : InlineFuseDriverBridge.checkLibNoProgCallsExcept fl.skip s = true := hBig'.1.1.2
      have hNd : (fl.fnsRun.map (·.name)).Nodup := hBig'.1.2
      let wBig := InlineFuseDriverBridge.unfusedWorldExcept fl.skip s.world fl.fnsRun
      have hBigWorld := CertifiedEntryFused.bigLoweredWorld_of_checkFieldLowerBig hlow hBig
      have hLift : CertifiedPassChain.RootLift internal cert plan l.lowered.program s.world wBig root :=
        CertifiedEntryFused.rootLift_of_checkFieldLowerChain hFl
      have hHasFns : InlineFuseProof.WorldHasFns wBig fl.fnsRun :=
        InlineFuseProof.overlayWorld_hasFns _ hNd
      have hAgreeBig : Agree wBig W (· ∈ byteNames) :=
        GlLimbPrimProof.agree_unfusedWorldExcept (fns := fl.fnsRun) hSkipB hAgreeSrc
      have hKernBig : KernelPrimContracts wBig :=
        KernelPrimSpec.KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible
          (GlLimbPrimProof.kernelPrimWorld_unfusedWorldExcept (fns := fl.fnsRun) hLib hKernWorldSrc)
      have hFcBig : FixedIxvmContracts wBig tbl :=
        FixedIxvmContracts.unfusedWorldExcept hLib hFixedContractsSrc
      have hDecBig : fixedWits.any (·.binding.idxIsLimbs) = true →
          Gadgets.WorldHasFn wBig GoldilocksLimbMul.glDecodePrimName ["p"]
            GuardedGlMul.expectedGlDecodePrimBody := fun hNeed => by
        simp only [hNeed, Bool.not_true, Bool.false_or] at hGlDec
        exact GlLimbPrimProof.glDecodePrim_unfusedWorldExcept (skip := fl.skip) (fns := fl.fnsRun)
          (GuardedGlMul.worldHasFn_of_checkGlDecodePrim hGlDec)
      have hOther : ∀ g chip, (g, chip) ∈ otherBindings →
          BigNatChainBridge.BigBoundSoundRelative internal cert plan wBig g chip 0
            (max 1 (CertifiedBlake3MmcsBinding.b3MAllSlack b3Wits)) := by
        intro g chip hmem
        rcases List.mem_append.mp hmem with hm | hm
        · exact CertifiedEntryLimbs.boundSound_of_checkGuardedLimbBindingsOn hLimbs 0 _
            (Nat.le_max_left 1 _) lp plan hlow g chip hm
        · exact BigNatChainBridge.BigBoundSoundRelative.mono (Nat.le_refl 0) (Nat.le_max_right 1 _)
            (CertifiedBlake3MmcsBinding.boundSound_of_checkB3MAllBindingsOn hB3 lp plan hlow g chip hm)
      exact mkResult wBig hBigWorld
        (fun maxDepth => fixedIxvm_guardedBoundHookCap (maxDepth := maxDepth) hProgFk
          hAgreeBig hKernBig hFcBig hDecBig hHasFns hFixedW hOther)
        (mkEntryToBig wBig fl.fnsRun hLift (worldMapAddrOk_unfusedWorldExcept fl.skip s fl.fnsRun) hHasFns
          (fun wFkBox _ _ _ _ => worldPreparedFnsOk_unfusedWorldExcept fl.skip s fkTy wFkBox hNd)
          hNoFk hRootSig)
    | none =>
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hMode
      obtain ⟨hBig, hFkIsPtr, hFnsInW, hLimbs, hB3, hFixedW, hNoFk, hRootSig⟩ := hMode
      let fns := l.lowered.program.functions
      have hBigWorld := CertifiedBuild.bigLoweredWorld_of_checkUnfused
        TypedGadgets.fieldCompatible64_goldilocks hlow s hBig
      have hLift : CertifiedPassChain.RootLift internal cert plan l.lowered.program s.world s.world root :=
        fun _ _ _ _ h' _ _ _ _ ev => ⟨h', ev⟩
      have hHasFns : InlineFuseProof.WorldHasFns s.world fns := fun f hf =>
        World.worldHasFn_of_check s (InlineFuseDriverBridge.head?_ne_dollar_of_qualified f.name)
          (checkFunction_of_checkFnTypedSource (List.all_eq_true.mp hFnsInW f hf))
      have hKernSrc : KernelPrimContracts s.world :=
        KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks hKern
      have hDecSrc : fixedWits.any (·.binding.idxIsLimbs) = true →
          Gadgets.WorldHasFn s.world GoldilocksLimbMul.glDecodePrimName ["p"]
            GuardedGlMul.expectedGlDecodePrimBody := fun hNeed => by
        simp only [hNeed, Bool.not_true, Bool.false_or] at hGlDec
        exact GuardedGlMul.worldHasFn_of_checkGlDecodePrim hGlDec
      have hOther : ∀ g chip, (g, chip) ∈ otherBindings →
          BigNatChainBridge.BigBoundSoundRelative internal cert plan s.world g chip 0
            (max 1 (CertifiedBlake3MmcsBinding.b3MAllSlack b3Wits)) := by
        intro g chip hmem
        rcases List.mem_append.mp hmem with hm | hm
        · exact CertifiedEntryLimbs.boundSound_of_checkGuardedLimbBindings hLimbs 0 _
            (Nat.le_max_left 1 _) lp plan hlow g chip hm
        · exact BigNatChainBridge.BigBoundSoundRelative.mono (Nat.le_refl 0) (Nat.le_max_right 1 _)
            (CertifiedGuardedBlake3.blakeSound hB3 lp plan hlow g chip hm)
      exact mkResult s.world hBigWorld
        (fun maxDepth => fixedIxvm_guardedBoundHookCap (maxDepth := maxDepth) hProgFk
          hAgreeSrc hKernSrc hFixedContractsSrc hDecSrc hHasFns hFixedW hOther)
        (mkEntryToBig s.world fns hLift (worldMapAddrOk_source s) hHasFns
          (fun wFkBox hEnumEq hPtrEq hBoxPtr _ => by
            have hIsPtrD : (bigFast internal cert).isPtrData S.layout.dFk = true :=
              hPtrEq.symm.trans hFkIsPtr
            obtain ⟨a, rfl⟩ := hBoxPtr hIsPtrD
            have hFkTyEq : fkTy = .ptr (.named fk.enumName []) := by
              simp [fkTy, hFkIsPtr]
            have hLocal : Lower.hasDoubleColon fk.enumName.toList = false := by
              rw [hEnumEq]
              apply Lower.hasDoubleColon_false_of_no_colon
              intro c hc
              simp only [TypedRep.dataName, String.toList_ofList, List.mem_cons] at hc
              rcases hc with rfl | hdig
              · decide
              · exact Lower.natDigits_no_colon S.layout.dFk c hdig
            have hTyEq : (Value.ptr (.enum (dataQName S.layout.dFk)) a : SourceValue GLF).type =
                (Lower.qualifyTy fkTy).toCore := by
              rw [hFkTyEq]
              rw [hEnumEq] at hLocal
              simp [Value.type, Lower.qualifyTy, Lower.qualifyName, hEnumEq, hLocal,
                Generic.Ty.toCore, TypedRep.dataQName, Generic.Instance.symbol]
            exact worldPreparedFnsOk_source s hFnsInW hTyEq (by simp [Generic.wellFormed]))
          hNoFk hRootSig)

/-- Soundness of `checkFixedSplitCertified`: a passing check plus FIR recheck constructs a
`CertifiedGuardedEntryLinked front 0` bundle with `entry = "MultiStark::ix_aggr"` and `arity = 10`. -/
theorem checkFixedSplitCertified_sound
    {l : Driver.TypedLinked} {front : Driver.Front}
    {opts : CertifiedPassChain.CertifiedBuildOptions} {fuelEraseMin : Nat}
    {tbl : FlatFixedTables}
    {c? : Option CertifiedEntryFused.FusedChainExcept}
    {fl? : Option CertifiedEntryFused.FieldLowerChain}
    {limbs : List (FunId × String)}
    {b3Wits : List CertifiedBlake3MmcsBinding.B3WitM}
    {msg : String}
    (hFront : IxCC.Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (hOk : checkFixedSplitCertified l front opts fuelEraseMin tbl c? fl? limbs b3Wits = .ok msg) :
    ∃ cl : CertifiedPassChain.CertifiedGuardedEntryLinked front 0,
      cl.entry = AggrStreamABI.Entry.envelopeSplitFixed.publicName ∧
      cl.arity = 10 ∧
      cl.levels = front.levels ∧
      cl.P4 = l.firWork ∧
      cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world := by
  dsimp only [checkFixedSplitCertified, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hOk
  split at hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · split at hOk
        · split at hOk
          · split at hOk
            · split at hOk
              · cases hOk
              · next hCore => exact fixedSplitCertifiedCore_sound hFront hCore
            · cases hOk
          · cases hOk
        · cases hOk
      · cases hOk
  · cases hOk

/-- info: 'IxCC.AiurBackend.FixedIxvmLinkProof.FixedIxvmContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FixedIxvmContracts.ofCheck

/-- info: 'IxCC.AiurBackend.FixedIxvmLinkProof.checkFkAccessorFir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkFkAccessorFir_sound

/-- info: 'IxCC.AiurBackend.FixedIxvmLinkProof.fixedKeyCallGuard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedKeyCallGuard

/-- info: 'IxCC.AiurBackend.FixedIxvmLinkProof.evalFn_replace_opaque_ptr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFn_replace_opaque_ptr

/-- info: 'IxCC.AiurBackend.FixedIxvmLinkProof.allocFirFixedKeyBox_btvr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms allocFirFixedKeyBox_btvr

/-- info: 'IxCC.AiurBackend.FixedIxvmLinkProof.checkFixedSplitCertified_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkFixedSplitCertified_sound

end IxCC.AiurBackend.FixedIxvmLinkProof
