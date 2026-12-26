import IxCCAiur.TypedForward.Case
import IxCCAiur.TypedBackward

set_option autoImplicit false

set_option linter.unusedTactic false

namespace IxCC.AiurBackend.TypedForward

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
  (BytesRep VR VRs EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   EvalCapArgs find?_eq_of_evalCapArgs)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.InlineFuseProof
  (isEnumFreeCoreTy isEnumFreeCoreTyList isEnumFreeCoreTyList_iff wellFormed_of_enumFreeCoreTy
   WorldProvidesFnTyped worldProvidesFnTyped_of_findFunction)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (u32CoreTy checkFnTyped worldProvidesFnTyped_of_checkFnTyped
   source_typed_array4 source_typed_array8 source_typed_tuple2
   prepare_u8_range_pair_source evalFnN_u8_range_pair_source
   prepare_u8_raw_xor_source evalFnN_u8_raw_xor_source)

/-! ## Section 3B & Section 4: Whole-Program Forward Induction (`eval_tCodeE_complete`,
`typed_forward_sound`, `typed_entry_forward_sound`) & Goldilocks Non-Vacuity Witness -/

section ForwardWholeProgram

/-! ### Section 3B.1 — Semantic Validity Domain (`TypedForwardDom`) & 56-Bit Execution Trace (`FirEvalWithinLimit`) -/

/-- Decidable semantic validity domain for static overflow-free forward simulation
under `TypedLower.lowerProgram`:
1. `natCoreProgram P cert = true` (certified shapes, distinct params/Nat pins, no word prims, core reps, flat `< 2^56` export params);
2. `typedOverflowFree P cert = true` (all `Nat` ops/coercions statically remain `< 2^56`);
3. `typedInhabitedDataOk P cert = true` (every valid `DataDecl` has a terminating base constructor);
4. `typedNoArrPrims P = true` (no `Prim.arr` array primitives). -/
def TypedForwardDom (P : Program) (cert : ShapeCert) : Prop :=
  TypedBackward.natCoreProgram P cert = true ∧
  TypedLower.typedOverflowFree P cert = true ∧
  TypedLower.typedInhabitedDataOk P cert = true ∧
  TypedLower.typedNoArrPrims P = true

mutual

/-- Dynamic 56-bit execution-trace invariant for `Fir.eval P k ρ J c`:
every intermediate non-call `evalRhs` along the executed path produces a `ValWithinLimit` value,
and every function call and join-point jump along the executed path preserves this invariant. -/
def FirEvalWithinLimit (P : Program) (k : Nat) (ρ : Env) (J : List Fir.JEntry) (c : Code) : Prop :=
  match c with
  | .bind x (.call f as) c' =>
    match evalArgs ρ as with
    | some vs =>
      FirEvalCallWithinLimit P k f vs ∧
      match evalCall P k f vs with
      | .ok v => FirEvalWithinLimit P k (ρ.insert x v) J c'
      | _ => True
    | none => True
  | .bind x r c' =>
    match evalRhs P ρ r with
    | .ok v => ValWithinLimit v ∧ FirEvalWithinLimit P k (ρ.insert x v) J c'
    | _ => True
  | .jp j ps r b c' =>
    FirEvalWithinLimit P k ρ
      ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J) c'
  | .jmp j as =>
    match _h : lookupJ j J, evalArgs ρ as with
    | some (e, rest), some vs =>
      if vs.length = e.params.length then
        if _hc : e.charged then
          match k with
          | 0 => True
          | k + 1 => FirEvalWithinLimit P k (bindAll e.env e.params vs) (e.after rest) e.body
        else FirEvalWithinLimit P k (bindAll e.env e.params vs) (e.after rest) e.body
      else True
    | _, _ => True
  | .case x alts d =>
    match ρ.get? x with
    | some v =>
      match v.asCtor P.known with
      | some (key, _) => FirEvalAltsWithinLimit P k ρ J key alts d
      | none => True
    | none => True
  | .ret _ => True
  | .tcall f as =>
    match evalArgs ρ as with
    | some vs => FirEvalCallWithinLimit P k f vs
    | none => True
  | .trap => True
termination_by (k, c.size + Fir.jweight J)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right
       have hw := Fir.lookupJ_weight j _h
       rw [Fir.JEntry.jweight_after]
       simp only [Fir.JEntry.weight, _hc, Bool.false_eq_true, ↓reduceIte] at hw
       simp only [Code.size]
       omega)
    | (apply Prod.Lex.right
       simp only [Code.size, Fir.jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte]
       omega)

/-- Dynamic 56-bit execution-trace invariant for `Fir.evalAlts`. -/
def FirEvalAltsWithinLimit (P : Program) (k : Nat) (ρ : Env) (J : List Fir.JEntry)
    (key : CtorKey) (alts : List Alt) (d : Option Code) : Prop :=
  match alts with
  | [] => match d with | some c => FirEvalWithinLimit P k ρ J c | none => True
  | .mk key' body :: rest =>
    if key' = key then FirEvalWithinLimit P k ρ J body
    else FirEvalAltsWithinLimit P k ρ J key rest d
termination_by (k, Code.altsSize alts + Code.optSize d + Fir.jweight J + 1)
decreasing_by
  all_goals apply Prod.Lex.right
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

/-- Dynamic 56-bit execution-trace invariant for `Fir.evalCall P k f vs`. -/
def FirEvalCallWithinLimit (P : Program) (k : Nat) (f : FunId) (vs : List Fir.Val) : Prop :=
  match P.fun? f with
  | some fd =>
    if vs.length = fd.params.length then
      match k with
      | 0 => True
      | k + 1 => FirEvalWithinLimit P k (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body
    else True
  | none => True
termination_by (k, 0)

end

theorem FirEvalWithinLimit_bindCall (P : Program) (k : Nat) (ρ : Env) (J : List Fir.JEntry)
    (x : Var) (f : FunId) (as : List Arg) (c' : Code) :
    FirEvalWithinLimit P k ρ J (.bind x (.call f as) c') =
      match evalArgs ρ as with
      | some vs =>
        FirEvalCallWithinLimit P k f vs ∧
        match evalCall P k f vs with
        | .ok v => FirEvalWithinLimit P k (ρ.insert x v) J c'
        | _ => True
      | none => True := by
  rw [FirEvalWithinLimit]

theorem FirEvalWithinLimit_bindRhs (P : Program) (k : Nat) (ρ : Env) (J : List Fir.JEntry)
    (x : Var) (r : Rhs) (c' : Code) (hnc : ∀ f as, r ≠ .call f as) :
    FirEvalWithinLimit P k ρ J (.bind x r c') =
      match evalRhs P ρ r with
      | .ok v => ValWithinLimit v ∧ FirEvalWithinLimit P k (ρ.insert x v) J c'
      | _ => True := by
  cases r with
  | call f as => exact absurd rfl (hnc f as)
  | arg _ | ctor _ _ | proj _ _ _ | prim _ _ => rw [FirEvalWithinLimit.eq_def]

theorem FirEvalWithinLimit_jp (P : Program) (k : Nat) (ρ : Env) (J : List Fir.JEntry)
    (j : JoinId) (ps : List Var) (r : Bool) (b c' : Code) :
    FirEvalWithinLimit P k ρ J (.jp j ps r b c') =
      FirEvalWithinLimit P k ρ
        ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J) c' := by
  rw [FirEvalWithinLimit]

theorem FirEvalWithinLimit_jmp (P : Program) (k : Nat) (ρ : Env) (J : List Fir.JEntry)
    (j : JoinId) (as : List Arg) :
    FirEvalWithinLimit P k ρ J (.jmp j as) =
      match lookupJ j J, evalArgs ρ as with
      | some (e, rest), some vs =>
        if vs.length = e.params.length then
          if e.charged then
            match k with
            | 0 => True
            | k + 1 => FirEvalWithinLimit P k (bindAll e.env e.params vs) (e.after rest) e.body
          else FirEvalWithinLimit P k (bindAll e.env e.params vs) (e.after rest) e.body
        else True
      | _, _ => True := by
  rw [FirEvalWithinLimit.eq_def]
  dsimp only
  split
  · rename_i e rest vs heq1 heq2
    simp [heq1, heq2]
  · rename_i hne
    cases h1 : lookupJ j J with
    | none => simp
    | some er =>
      cases h2 : evalArgs ρ as with
      | none => simp
      | some vs => exact False.elim (hne er.1 er.2 vs h1 h2)

theorem FirEvalWithinLimit_case (P : Program) (k : Nat) (ρ : Env) (J : List Fir.JEntry)
    (x : Var) (alts : List Alt) (d : Option Code) :
    FirEvalWithinLimit P k ρ J (.case x alts d) =
      match ρ.get? x with
      | some v =>
        match v.asCtor P.known with
        | some (key, _) => FirEvalAltsWithinLimit P k ρ J key alts d
        | none => True
      | none => True := by
  rw [FirEvalWithinLimit]

theorem FirEvalWithinLimit_tcall (P : Program) (k : Nat) (ρ : Env) (J : List Fir.JEntry)
    (f : FunId) (as : List Arg) :
    FirEvalWithinLimit P k ρ J (.tcall f as) =
      match evalArgs ρ as with
      | some vs => FirEvalCallWithinLimit P k f vs
      | none => True := by
  rw [FirEvalWithinLimit]

theorem FirEvalAltsWithinLimit_nil (P : Program) (k : Nat) (ρ : Env) (J : List Fir.JEntry)
    (key : CtorKey) (d : Option Code) :
    FirEvalAltsWithinLimit P k ρ J key [] d =
      match d with | some c => FirEvalWithinLimit P k ρ J c | none => True := by
  rw [FirEvalAltsWithinLimit.eq_def]

theorem FirEvalAltsWithinLimit_cons (P : Program) (k : Nat) (ρ : Env) (J : List Fir.JEntry)
    (key key' : CtorKey) (body : Code) (rest : List Alt) (d : Option Code) :
    FirEvalAltsWithinLimit P k ρ J key (.mk key' body :: rest) d =
      if key' = key then FirEvalWithinLimit P k ρ J body
      else FirEvalAltsWithinLimit P k ρ J key rest d := by
  rw [FirEvalAltsWithinLimit.eq_def]

theorem FirEvalCallWithinLimit_of (P : Program) (k : Nat) (f : FunId) (vs : List Fir.Val) :
    FirEvalCallWithinLimit P k f vs =
      match P.fun? f with
      | some fd =>
        if vs.length = fd.params.length then
          match k with
          | 0 => True
          | k + 1 => FirEvalWithinLimit P k (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body
        else True
      | none => True := by
  rw [FirEvalCallWithinLimit]

/-! ### Section 3B.2 — Capture-Filtering Free-Name Analysis (`freeCodeNames'`, `collectJpCaptures_fwd_poly`) -/

section FreeNamesPure

/-- Public mirror of `TypedLower.freeArgNames`. -/
def freeArgNames' (vm : TVarMap) (bound : List Var) : Arg → List String
  | .var x =>
    if bound.contains x then []
    else match vm.lookup x with | some (nm, _) => [nm] | none => []
  | _ => []

/-- Public mirror of `TypedLower.freeArgsNames`. -/
def freeArgsNames' (vm : TVarMap) (bound : List Var) (as : List Arg) : List String :=
  as.flatMap (freeArgNames' vm bound)

/-- Public mirror of `TypedLower.freeRhsNames`. -/
def freeRhsNames' (vm : TVarMap) (bound : List Var) : Rhs → List String
  | .arg a => freeArgNames' vm bound a
  | .ctor _ as | .prim _ as | .call _ as => freeArgsNames' vm bound as
  | .proj x _ _ => freeArgNames' vm bound (.var x)

/-- Public mirror of `TypedLower.addUniqueStrs`. -/
def addUniqueStrs' (acc : List String) (xs : List String) : List String :=
  xs.foldl (init := acc) fun a s => if a.contains s then a else s :: a

mutual

/-- Public mirror of `TypedLower.freeCodeNamesAcc`. -/
def freeCodeNamesAcc' (vm : TVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) : Code → List String
  | .bind x r k =>
    let acc1 := addUniqueStrs' acc (freeRhsNames' vm bound r)
    freeCodeNamesAcc' vm (x :: bound) jmap acc1 k
  | .jp j' ps' isRec' b' k' =>
    let bf := freeCodeNamesAcc' vm (ps' ++ bound) (if isRec' then (j', []) :: jmap else jmap) [] b'
    let acc1 := addUniqueStrs' acc bf
    freeCodeNamesAcc' vm bound ((j', bf) :: jmap) acc1 k'
  | .jmp j' as =>
    let acc1 := addUniqueStrs' acc ((jmap.lookup j').getD [])
    addUniqueStrs' acc1 (freeArgsNames' vm bound as)
  | .case x alts d =>
    let acc1 := addUniqueStrs' acc (freeArgNames' vm bound (.var x))
    let acc2 := freeAltsNamesAcc' vm bound jmap acc1 alts
    freeOptNamesAcc' vm bound jmap acc2 d
  | .ret a => addUniqueStrs' acc (freeArgNames' vm bound a)
  | .tcall _ as => addUniqueStrs' acc (freeArgsNames' vm bound as)
  | .trap => acc

/-- Public mirror of `TypedLower.freeAltsNamesAcc`. -/
def freeAltsNamesAcc' (vm : TVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) : List Alt → List String
  | [] => acc
  | .mk _ b :: rest =>
    let acc1 := freeCodeNamesAcc' vm bound jmap acc b
    freeAltsNamesAcc' vm bound jmap acc1 rest

/-- Public mirror of `TypedLower.freeOptNamesAcc`. -/
def freeOptNamesAcc' (vm : TVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) : Option Code → List String
  | none => acc
  | some c => freeCodeNamesAcc' vm bound jmap acc c

end

/-- Public mirror of `TypedLower.freeCodeNames`. -/
def freeCodeNames' (vm : TVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (c : Code) : List String :=
  freeCodeNamesAcc' vm bound jmap [] c

/-- Join-point capture map corresponding to `jenv`. -/
def jenvMapOf (jenv : List TJEntry) : List (JoinId × List String) :=
  jenv.map fun je => (je.id, je.capVars.map Prod.fst)

private theorem mem_addUniqueStrs' {acc xs : List String} {s : String} :
    s ∈ addUniqueStrs' acc xs ↔ s ∈ acc ∨ s ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [addUniqueStrs']
  | cons x tl ih =>
    simp only [addUniqueStrs', List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases hc : acc.contains x = true
    · simp only [hc, ↓reduceIte, List.mem_cons]
      have hx : x ∈ acc := List.contains_iff_mem.mp hc
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hx
        · exact Or.inr h
    · have hcf : acc.contains x = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      tauto

mutual

private theorem mem_freeCodeNamesAcc'_iff (vm : TVarMap) :
    ∀ (c : Code) (bound : List Var) (jmap : List (JoinId × List String))
      (acc : List String) (s : String),
      s ∈ freeCodeNamesAcc' vm bound jmap acc c ↔
        s ∈ acc ∨ s ∈ freeCodeNamesAcc' vm bound jmap [] c
  | .bind x r k, bound, jmap, acc, s => by
    simp only [freeCodeNamesAcc']
    rw [mem_freeCodeNamesAcc'_iff vm k (x :: bound) jmap (addUniqueStrs' acc _),
        mem_freeCodeNamesAcc'_iff vm k (x :: bound) jmap (addUniqueStrs' [] _),
        mem_addUniqueStrs', mem_addUniqueStrs']
    simp only [List.not_mem_nil, false_or]
    tauto
  | .jp j' ps' isRec' b' k', bound, jmap, acc, s => by
    simp only [freeCodeNamesAcc']
    rw [mem_freeCodeNamesAcc'_iff vm k' bound _ (addUniqueStrs' acc _),
        mem_freeCodeNamesAcc'_iff vm k' bound _ (addUniqueStrs' [] _),
        mem_addUniqueStrs', mem_addUniqueStrs']
    simp only [List.not_mem_nil, false_or]
    tauto
  | .jmp j' as, bound, jmap, acc, s => by
    simp only [freeCodeNamesAcc', mem_addUniqueStrs', List.not_mem_nil, false_or]
    tauto
  | .case x alts d, bound, jmap, acc, s => by
    simp only [freeCodeNamesAcc']
    rw [mem_freeOptNamesAcc'_iff vm d bound jmap,
        mem_freeOptNamesAcc'_iff vm d bound jmap (freeAltsNamesAcc' vm bound jmap (addUniqueStrs' [] _) alts),
        mem_freeAltsNamesAcc'_iff vm alts bound jmap (addUniqueStrs' acc _),
        mem_freeAltsNamesAcc'_iff vm alts bound jmap (addUniqueStrs' [] _),
        mem_addUniqueStrs', mem_addUniqueStrs']
    simp only [List.not_mem_nil, false_or]
    tauto
  | .ret a, bound, jmap, acc, s => by
    simp only [freeCodeNamesAcc', mem_addUniqueStrs', List.not_mem_nil, false_or]
  | .tcall _ as, bound, jmap, acc, s => by
    simp only [freeCodeNamesAcc', mem_addUniqueStrs', List.not_mem_nil, false_or]
  | .trap, _, _, acc, s => by
    simp [freeCodeNamesAcc']

private theorem mem_freeAltsNamesAcc'_iff (vm : TVarMap) :
    ∀ (alts : List Alt) (bound : List Var) (jmap : List (JoinId × List String))
      (acc : List String) (s : String),
      s ∈ freeAltsNamesAcc' vm bound jmap acc alts ↔
        s ∈ acc ∨ s ∈ freeAltsNamesAcc' vm bound jmap [] alts
  | [], _, _, acc, s => by simp [freeAltsNamesAcc']
  | .mk _ b :: rest, bound, jmap, acc, s => by
    simp only [freeAltsNamesAcc']
    rw [mem_freeAltsNamesAcc'_iff vm rest bound jmap (freeCodeNamesAcc' vm bound jmap acc b),
        mem_freeAltsNamesAcc'_iff vm rest bound jmap (freeCodeNamesAcc' vm bound jmap [] b),
        mem_freeCodeNamesAcc'_iff vm b bound jmap acc]
    tauto

private theorem mem_freeOptNamesAcc'_iff (vm : TVarMap) :
    ∀ (d : Option Code) (bound : List Var) (jmap : List (JoinId × List String))
      (acc : List String) (s : String),
      s ∈ freeOptNamesAcc' vm bound jmap acc d ↔
        s ∈ acc ∨ s ∈ freeOptNamesAcc' vm bound jmap [] d
  | none, _, _, acc, s => by simp [freeOptNamesAcc']
  | some c, bound, jmap, acc, s => mem_freeCodeNamesAcc'_iff vm c bound jmap acc s

end

private theorem freeArgNames'_sub {vm1 vm2 : TVarMap} {bound1 bound2 : List Var}
    {extra : String → Prop}
    (hvm : ∀ x nm r, x ∉ bound1 → vm1.lookup x = some (nm, r) →
      extra nm ∨ (x ∉ bound2 ∧ ∃ r', vm2.lookup x = some (nm, r')))
    {a : Arg} {s : String} (ha : s ∈ freeArgNames' vm1 bound1 a) :
    extra s ∨ s ∈ freeArgNames' vm2 bound2 a := by
  cases a with
  | var y =>
    simp only [freeArgNames'] at ha ⊢
    by_cases hy1 : bound1.contains y = true
    · rw [hy1] at ha; simp at ha
    · have hy1f : bound1.contains y = false := Bool.eq_false_iff.mpr hy1
      rw [hy1f] at ha
      simp only [Bool.false_eq_true, ↓reduceIte] at ha
      cases hl1 : vm1.lookup y with
      | none => rw [hl1] at ha; simp at ha
      | some p =>
        rcases p with ⟨ny, ry⟩
        rw [hl1] at ha
        simp only [List.mem_singleton] at ha; subst ha
        have hyNi : y ∉ bound1 := fun hm => hy1 (List.contains_iff_mem.mpr hm)
        rcases hvm y s ry hyNi hl1 with hex | ⟨hyNi2, r', hl2⟩
        · exact Or.inl hex
        · right
          have hy2f : bound2.contains y = false :=
            Bool.eq_false_iff.mpr (fun hc => hyNi2 (List.contains_iff_mem.mp hc))
          rw [hy2f, hl2]; simp
  | lit _ | erased => simp [freeArgNames'] at ha

private theorem freeArgsNames'_sub {vm1 vm2 : TVarMap} {bound1 bound2 : List Var}
    {extra : String → Prop}
    (hvm : ∀ x nm r, x ∉ bound1 → vm1.lookup x = some (nm, r) →
      extra nm ∨ (x ∉ bound2 ∧ ∃ r', vm2.lookup x = some (nm, r')))
    {as : List Arg} {s : String} (has : s ∈ freeArgsNames' vm1 bound1 as) :
    extra s ∨ s ∈ freeArgsNames' vm2 bound2 as := by
  obtain ⟨a, haMem, hsa⟩ := List.mem_flatMap.mp has
  rcases freeArgNames'_sub hvm hsa with hex | h2
  · exact Or.inl hex
  · exact Or.inr (List.mem_flatMap.mpr ⟨a, haMem, h2⟩)

private theorem freeRhsNames'_sub {vm1 vm2 : TVarMap} {bound1 bound2 : List Var}
    {extra : String → Prop}
    (hvm : ∀ x nm r, x ∉ bound1 → vm1.lookup x = some (nm, r) →
      extra nm ∨ (x ∉ bound2 ∧ ∃ r', vm2.lookup x = some (nm, r')))
    {r : Rhs} {s : String} (hr : s ∈ freeRhsNames' vm1 bound1 r) :
    extra s ∨ s ∈ freeRhsNames' vm2 bound2 r := by
  cases r with
  | arg a => exact freeArgNames'_sub hvm hr
  | ctor _ as | prim _ as | call _ as => exact freeArgsNames'_sub hvm hr
  | proj y _ _ =>
    simp only [freeRhsNames'] at hr ⊢
    exact freeArgNames'_sub hvm hr

/- Generalized substitution / monotonicity lemma for `freeCodeNames'`. -/
mutual

private theorem freeCodeNames'_sub :
    ∀ (c : Code) {vm1 vm2 : TVarMap} {bound1 bound2 : List Var}
      {jmap1 jmap2 : List (JoinId × List String)} {extra : String → Prop},
      (∀ x nm r, x ∉ bound1 → vm1.lookup x = some (nm, r) →
        extra nm ∨ (x ∉ bound2 ∧ ∃ r', vm2.lookup x = some (nm, r'))) →
      (∀ j s, s ∈ (jmap1.lookup j).getD [] → extra s ∨ s ∈ (jmap2.lookup j).getD []) →
      ∀ s ∈ freeCodeNames' vm1 bound1 jmap1 c, extra s ∨ s ∈ freeCodeNames' vm2 bound2 jmap2 c
  | .bind x r k, vm1, vm2, bound1, bound2, jmap1, jmap2, extra, hvm, hjmap, s, hs => by
    simp only [freeCodeNames', freeCodeNamesAcc'] at hs ⊢
    rw [mem_freeCodeNamesAcc'_iff, mem_addUniqueStrs'] at hs
    rw [mem_freeCodeNamesAcc'_iff, mem_addUniqueStrs']
    simp only [List.not_mem_nil, false_or] at hs ⊢
    rcases hs with hr | hk
    · rcases freeRhsNames'_sub hvm hr with hex | h2
      · exact Or.inl hex
      · exact Or.inr (Or.inl h2)
    · have hvm' : ∀ y nm ry, y ∉ x :: bound1 → vm1.lookup y = some (nm, ry) →
          extra nm ∨ (y ∉ x :: bound2 ∧ ∃ r', vm2.lookup y = some (nm, r')) := by
        intro y nm ry hni hl
        simp only [List.mem_cons, not_or] at hni
        rcases hvm y nm ry hni.2 hl with hex | ⟨hni2, r', hl2⟩
        · exact Or.inl hex
        · exact Or.inr ⟨by simp [hni.1, hni2], r', hl2⟩
      rcases freeCodeNames'_sub k hvm' hjmap s hk with hex | h2
      · exact Or.inl hex
      · exact Or.inr (Or.inr h2)
  | .jp j' ps' isRec' b' k', vm1, vm2, bound1, bound2, jmap1, jmap2, extra, hvm, hjmap, s, hs => by
    simp only [freeCodeNames', freeCodeNamesAcc'] at hs ⊢
    set jm1' := if isRec' then (j', []) :: jmap1 else jmap1
    set jm2' := if isRec' then (j', []) :: jmap2 else jmap2
    set bf1 := freeCodeNamesAcc' vm1 (ps' ++ bound1) jm1' [] b'
    set bf2 := freeCodeNamesAcc' vm2 (ps' ++ bound2) jm2' [] b'
    have hvmB : ∀ y nm ry, y ∉ ps' ++ bound1 → vm1.lookup y = some (nm, ry) →
        extra nm ∨ (y ∉ ps' ++ bound2 ∧ ∃ r', vm2.lookup y = some (nm, r')) := by
      intro y nm ry hni hl
      simp only [List.mem_append, not_or] at hni
      rcases hvm y nm ry hni.2 hl with hex | ⟨hni2, r', hl2⟩
      · exact Or.inl hex
      · exact Or.inr ⟨by simp [hni.1, hni2], r', hl2⟩
    have hjmB : ∀ j0 s0, s0 ∈ (jm1'.lookup j0).getD [] → extra s0 ∨ s0 ∈ (jm2'.lookup j0).getD [] := by
      intro j0 s0 hs0
      cases hrec : isRec' with
      | false =>
        simp only [jm1', jm2', hrec, Bool.false_eq_true, ↓reduceIte] at hs0 ⊢
        exact hjmap j0 s0 hs0
      | true =>
        simp only [jm1', jm2', hrec, ↓reduceIte] at hs0 ⊢
        by_cases hjEq : j0 = j'
        · subst hjEq; simp at hs0
        · simp only [List.lookup, beq_false_of_ne hjEq] at hs0 ⊢
          exact hjmap j0 s0 hs0
    have hbf : ∀ s0 ∈ bf1, extra s0 ∨ s0 ∈ bf2 :=
      fun s0 hs0 => freeCodeNames'_sub b' hvmB hjmB s0 hs0
    have hjmK : ∀ j0 s0, s0 ∈ (((j', bf1) :: jmap1).lookup j0).getD [] →
        extra s0 ∨ s0 ∈ (((j', bf2) :: jmap2).lookup j0).getD [] := by
      intro j0 s0 hs0
      by_cases hjEq : j0 = j'
      · subst hjEq
        simp only [List.lookup, beq_self_eq_true, Option.getD_some] at hs0 ⊢
        exact hbf s0 hs0
      · simp only [List.lookup, beq_false_of_ne hjEq] at hs0 ⊢
        exact hjmap j0 s0 hs0
    rw [mem_freeCodeNamesAcc'_iff, mem_addUniqueStrs'] at hs
    rw [mem_freeCodeNamesAcc'_iff, mem_addUniqueStrs']
    simp only [List.not_mem_nil, false_or] at hs ⊢
    rcases hs with hb | hk
    · rcases hbf s hb with hex | h2
      · exact Or.inl hex
      · exact Or.inr (Or.inl h2)
    · rcases freeCodeNames'_sub k' hvm hjmK s hk with hex | h2
      · exact Or.inl hex
      · exact Or.inr (Or.inr h2)
  | .jmp j' as, vm1, vm2, bound1, bound2, jmap1, jmap2, extra, hvm, hjmap, s, hs => by
    simp only [freeCodeNames', freeCodeNamesAcc', mem_addUniqueStrs', List.not_mem_nil, false_or] at hs ⊢
    rcases hs with hj | has
    · rcases hjmap j' s hj with hex | h2
      · exact Or.inl hex
      · exact Or.inr (Or.inl h2)
    · rcases freeArgsNames'_sub hvm has with hex | h2
      · exact Or.inl hex
      · exact Or.inr (Or.inr h2)
  | .case x alts d, vm1, vm2, bound1, bound2, jmap1, jmap2, extra, hvm, hjmap, s, hs => by
    simp only [freeCodeNames', freeCodeNamesAcc'] at hs ⊢
    rw [mem_freeOptNamesAcc'_iff, mem_freeAltsNamesAcc'_iff, mem_addUniqueStrs'] at hs
    rw [mem_freeOptNamesAcc'_iff, mem_freeAltsNamesAcc'_iff, mem_addUniqueStrs']
    simp only [List.not_mem_nil, false_or] at hs ⊢
    rcases hs with (hx | halts) | hd
    · rcases freeArgNames'_sub hvm hx with hex | h2
      · exact Or.inl hex
      · exact Or.inr (Or.inl (Or.inl h2))
    · rcases freeAltsNames'_sub alts hvm hjmap s halts with hex | h2
      · exact Or.inl hex
      · exact Or.inr (Or.inl (Or.inr h2))
    · rcases freeOptNames'_sub d hvm hjmap s hd with hex | h2
      · exact Or.inl hex
      · exact Or.inr (Or.inr h2)
  | .ret a, vm1, vm2, bound1, bound2, _, _, extra, hvm, _, s, hs => by
    simp only [freeCodeNames', freeCodeNamesAcc', mem_addUniqueStrs', List.not_mem_nil, false_or] at hs ⊢
    exact freeArgNames'_sub hvm hs
  | .tcall _ as, vm1, vm2, bound1, bound2, _, _, extra, hvm, _, s, hs => by
    simp only [freeCodeNames', freeCodeNamesAcc', mem_addUniqueStrs', List.not_mem_nil, false_or] at hs ⊢
    exact freeArgsNames'_sub hvm hs
  | .trap, _, _, _, _, _, _, _, _, _, _, hs => by simp [freeCodeNames', freeCodeNamesAcc'] at hs

private theorem freeAltsNames'_sub :
    ∀ (alts : List Alt) {vm1 vm2 : TVarMap} {bound1 bound2 : List Var}
      {jmap1 jmap2 : List (JoinId × List String)} {extra : String → Prop},
      (∀ x nm r, x ∉ bound1 → vm1.lookup x = some (nm, r) →
        extra nm ∨ (x ∉ bound2 ∧ ∃ r', vm2.lookup x = some (nm, r'))) →
      (∀ j s, s ∈ (jmap1.lookup j).getD [] → extra s ∨ s ∈ (jmap2.lookup j).getD []) →
      ∀ s ∈ freeAltsNamesAcc' vm1 bound1 jmap1 [] alts,
        extra s ∨ s ∈ freeAltsNamesAcc' vm2 bound2 jmap2 [] alts
  | [], _, _, _, _, _, _, _, _, _, _, hs => by simp [freeAltsNamesAcc'] at hs
  | .mk _ b :: rest, vm1, vm2, bound1, bound2, jmap1, jmap2, extra, hvm, hjmap, s, hs => by
    simp only [freeAltsNamesAcc'] at hs ⊢
    rw [mem_freeAltsNamesAcc'_iff] at hs ⊢
    rcases hs with hb | hrest
    · rcases freeCodeNames'_sub b hvm hjmap s hb with hex | h2
      · exact Or.inl hex
      · exact Or.inr (Or.inl h2)
    · rcases freeAltsNames'_sub rest hvm hjmap s hrest with hex | h2
      · exact Or.inl hex
      · exact Or.inr (Or.inr h2)

private theorem freeOptNames'_sub :
    ∀ (d : Option Code) {vm1 vm2 : TVarMap} {bound1 bound2 : List Var}
      {jmap1 jmap2 : List (JoinId × List String)} {extra : String → Prop},
      (∀ x nm r, x ∉ bound1 → vm1.lookup x = some (nm, r) →
        extra nm ∨ (x ∉ bound2 ∧ ∃ r', vm2.lookup x = some (nm, r'))) →
      (∀ j s, s ∈ (jmap1.lookup j).getD [] → extra s ∨ s ∈ (jmap2.lookup j).getD []) →
      ∀ s ∈ freeOptNamesAcc' vm1 bound1 jmap1 [] d,
        extra s ∨ s ∈ freeOptNamesAcc' vm2 bound2 jmap2 [] d
  | none, _, _, _, _, _, _, _, _, _, _, hs => by simp [freeOptNamesAcc'] at hs
  | some c, _, _, _, _, _, _, _, hvm, hjmap, s, hs => freeCodeNames'_sub c hvm hjmap s hs

end

mutual

private theorem freeCodeNamesAcc'_nil :
    ∀ (c : Code) (bound : List Var) (jmap : List (JoinId × List String)),
      (∀ j, (jmap.lookup j).getD [] = []) →
      freeCodeNamesAcc' [] bound jmap [] c = []
  | .bind x r k, bound, jmap, hjm => by
    have ha : ∀ a, freeArgNames' [] bound a = [] := by
      intro a; cases a with | var _ => simp [freeArgNames'] | lit _ | erased => rfl
    have has : ∀ as, freeArgsNames' [] bound as = [] := by
      intro as; induction as with | nil => rfl | cons _ _ _ => simp [freeArgsNames', ha]
    have hr : freeRhsNames' [] bound r = [] := by
      cases r with | arg a => exact ha a | ctor _ as | prim _ as | call _ as => exact has as | proj y _ _ => exact ha (.var y)
    simp only [freeCodeNamesAcc', hr, addUniqueStrs', List.foldl_nil]
    exact freeCodeNamesAcc'_nil k (x :: bound) jmap hjm
  | .jp j' ps' isRec' b' k', bound, jmap, hjm => by
    have hjmB : ∀ j, ((if isRec' then (j', []) :: jmap else jmap).lookup j).getD [] = [] := by
      intro j; cases isRec' with
      | false => exact hjm j
      | true =>
        by_cases hj : j = j'
        · subst hj; simp
        · simp [List.lookup, beq_false_of_ne hj, hjm j]
    have hb := freeCodeNamesAcc'_nil b' (ps' ++ bound) _ hjmB
    simp only [freeCodeNamesAcc', hb, addUniqueStrs', List.foldl_nil]
    have hjmK : ∀ j, (((j', []) :: jmap).lookup j).getD [] = [] := by
      intro j; by_cases hj : j = j'
      · subst hj; simp
      · simp [List.lookup, beq_false_of_ne hj, hjm j]
    exact freeCodeNamesAcc'_nil k' bound _ hjmK
  | .jmp j' as, bound, jmap, hjm => by
    have ha : ∀ a, freeArgNames' [] bound a = [] := by
      intro a; cases a with | var _ => simp [freeArgNames'] | lit _ | erased => rfl
    have has : ∀ as, freeArgsNames' [] bound as = [] := by
      intro as; induction as with | nil => rfl | cons _ _ _ => simp [freeArgsNames', ha]
    simp [freeCodeNamesAcc', hjm j', has, addUniqueStrs']
  | .case x alts d, bound, jmap, hjm => by
    have hx : freeArgNames' [] bound (.var x) = [] := by simp [freeArgNames']
    simp only [freeCodeNamesAcc', hx, addUniqueStrs', List.foldl_nil]
    rw [freeAltsNamesAcc'_nil alts bound jmap hjm]
    exact freeOptNamesAcc'_nil d bound jmap hjm
  | .ret a, bound, _, _ => by
    have ha : freeArgNames' [] bound a = [] := by
      cases a with | var _ => simp [freeArgNames'] | lit _ | erased => rfl
    simp [freeCodeNamesAcc', ha, addUniqueStrs']
  | .tcall _ as, bound, _, _ => by
    have ha : ∀ a, freeArgNames' [] bound a = [] := by
      intro a; cases a with | var _ => simp [freeArgNames'] | lit _ | erased => rfl
    have has : ∀ as, freeArgsNames' [] bound as = [] := by
      intro as; induction as with | nil => rfl | cons _ _ _ => simp [freeArgsNames', ha]
    simp [freeCodeNamesAcc', has, addUniqueStrs']
  | .trap, _, _, _ => rfl

private theorem freeAltsNamesAcc'_nil :
    ∀ (alts : List Alt) (bound : List Var) (jmap : List (JoinId × List String)),
      (∀ j, (jmap.lookup j).getD [] = []) →
      freeAltsNamesAcc' [] bound jmap [] alts = []
  | [], _, _, _ => rfl
  | .mk _ b :: rest, bound, jmap, hjm => by
    simp only [freeAltsNamesAcc', freeCodeNamesAcc'_nil b bound jmap hjm]
    exact freeAltsNamesAcc'_nil rest bound jmap hjm

private theorem freeOptNamesAcc'_nil :
    ∀ (d : Option Code) (bound : List Var) (jmap : List (JoinId × List String)),
      (∀ j, (jmap.lookup j).getD [] = []) →
      freeOptNamesAcc' [] bound jmap [] d = []
  | none, _, _, _ => rfl
  | some c, bound, jmap, hjm => freeCodeNamesAcc'_nil c bound jmap hjm

end

/-- Every name returned by `freeCodeNames' vm bound jmap c` comes from `vm` or `jmap`. -/
private theorem freeCodeNames'_mem_scope {vm : TVarMap} {bound : List Var}
    {jmap : List (JoinId × List String)} {c : Code} {s : String}
    (hs : s ∈ freeCodeNames' vm bound jmap c) :
    s ∈ vm.map (fun p => p.2.1) ∨ ∃ p ∈ jmap, s ∈ p.2 := by
  have h := freeCodeNames'_sub c (vm2 := []) (bound2 := bound) (jmap2 := [])
    (extra := fun nm => nm ∈ vm.map (fun p => p.2.1) ∨ ∃ p ∈ jmap, nm ∈ p.2)
    (fun x nm r _ hl => Or.inl (Or.inl (List.mem_map.mpr ⟨(x, (nm, r)), mem_of_lookup_eq_some_fwd hl, rfl⟩)))
    (fun j nm hnm => by
      cases hl : jmap.lookup j with
      | none => simp [hl] at hnm
      | some ls =>
        simp only [hl, Option.getD_some] at hnm
        exact Or.inl (Or.inr ⟨(j, ls), mem_of_lookup_eq_some_fwd hl, hnm⟩))
    s hs
  rcases h with hex | hemp
  · exact hex
  · exfalso
    rw [freeCodeNames', freeCodeNamesAcc'_nil c bound [] (fun _ => rfl)] at hemp
    cases hemp

private theorem dedupByFst_fwd_spec :
    ∀ (xs acc : List (String × Rep)),
      (acc.map Prod.fst).Nodup →
      let res := xs.foldl (init := acc) fun a p => if a.any (·.1 == p.1) then a else a ++ [p]
      (res.map Prod.fst).Nodup ∧
      (∀ p ∈ res, p ∈ acc ∨ p ∈ xs) ∧
      (∀ nm, nm ∈ acc.map Prod.fst ∨ nm ∈ xs.map Prod.fst → nm ∈ res.map Prod.fst)
  | [], acc, hnd => ⟨hnd, fun _ h => Or.inl h, fun _ h => by rcases h with h1 | h2; exact h1; cases h2⟩
  | p :: xs, acc, hnd => by
    simp only [List.foldl_cons]
    by_cases hany : acc.any (·.1 == p.1) = true
    · simp only [hany, ↓reduceIte]
      have hpMem : p.1 ∈ acc.map Prod.fst := by
        obtain ⟨q, hq, hqEq⟩ := List.any_eq_true.mp hany
        exact List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp hqEq⟩
      obtain ⟨hnd', hmem', hcov'⟩ := dedupByFst_fwd_spec xs acc hnd
      refine ⟨hnd', fun q hq => ?_, fun nm hnm => ?_⟩
      · rcases hmem' q hq with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · apply hcov'
        rcases hnm with h1 | h2
        · exact Or.inl h1
        · rcases List.mem_cons.mp h2 with rfl | htl
          · exact Or.inl hpMem
          · exact Or.inr htl
    · have hanyf : acc.any (·.1 == p.1) = false := Bool.eq_false_iff.mpr hany
      simp only [hanyf, Bool.false_eq_true, ↓reduceIte]
      have hni : p.1 ∉ acc.map Prod.fst := by
        intro hmem
        obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hmem
        exact hany (List.any_eq_true.mpr ⟨q, hq, beq_iff_eq.mpr hqEq⟩)
      have hnd1 : ((acc ++ [p]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hni ha
      obtain ⟨hnd', hmem', hcov'⟩ := dedupByFst_fwd_spec xs (acc ++ [p]) hnd1
      refine ⟨hnd', fun q hq => ?_, fun nm hnm => ?_⟩
      · rcases hmem' q hq with h1 | h2
        · rcases List.mem_append.mp h1 with ha | hp'
          · exact Or.inl ha
          · simp only [List.mem_singleton] at hp'; subst hp'; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · apply hcov'
        rcases hnm with h1 | h2
        · exact Or.inl (by simp [h1])
        · rcases List.mem_cons.mp h2 with rfl | htl
          · exact Or.inl (by simp)
          · exact Or.inr htl

/-- Polymorphic forward specification of `TypedLower.collectJpCaptures` (covering BOTH
`filterCaps = false` and `filterCaps = true`, proving nodup, subset, AND completeness!). -/
private theorem collectJpCaptures_fwd_poly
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
          allScope.filter fun (p : String × Rep) => needed.contains p.1)
    (hFreeEq : ∀ vm bound jmap c, fFree vm bound jmap c = freeCodeNames' vm bound jmap c) :
    ∀ vm jenv ps j isRec body fc,
      let caps := fCap vm jenv ps j isRec body fc
      let initJmap := if isRec then (j, []) :: jenvMapOf jenv else jenvMapOf jenv
      (caps.map Prod.fst).Nodup ∧
      (∀ p ∈ caps, p ∈ (vm.map fun (q : Var × String × Rep) => q.2) ++ jenv.flatMap TJEntry.capVars) ∧
      (fc = false → ∀ nm ∈ (vm.map fun q => q.2.1) ++ jenv.flatMap (fun je => je.capVars.map Prod.fst),
        nm ∈ caps.map Prod.fst) ∧
      (fc = true →
        (∀ nm ∈ caps.map Prod.fst, nm ∈ freeCodeNames' vm ps initJmap body) ∧
        (∀ nm ∈ freeCodeNames' vm ps initJmap body, nm ∈ caps.map Prod.fst)) := by
  intro vm jenv ps j isRec body fc
  rw [hDef]
  set src := (vm.map fun (q : Var × String × Rep) => q.2) ++ jenv.flatMap TJEntry.capVars
  obtain ⟨hnd, hmem, hcov⟩ := dedupByFst_fwd_spec src [] List.nodup_nil
  have hmem' : ∀ p ∈ src.foldl (init := []) (fun a p => if a.any (·.1 == p.1) then a else a ++ [p]),
      p ∈ src := fun p hp => (hmem p hp).resolve_left (by simp)
  have hsrcFst : src.map Prod.fst =
      (vm.map fun q => q.2.1) ++ jenv.flatMap (fun je => je.capVars.map Prod.fst) := by
    simp only [src, List.map_append, List.map_map, List.map_flatMap]
    rfl
  cases fc with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine ⟨hnd, hmem', fun _ nm hnm => hcov nm (Or.inr (hsrcFst.symm ▸ hnm)), fun h => by cases h⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hFreeEq]
    set initJmap := if isRec then (j, []) :: jenvMapOf jenv else jenvMapOf jenv
    set allScope := src.foldl (init := []) (fun a p => if a.any (·.1 == p.1) then a else a ++ [p])
    refine ⟨List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hnd,
            fun p hp => hmem' p (List.mem_of_mem_filter hp),
            (fun h => by cases h), fun _ => ⟨?_, ?_⟩⟩
    · intro nm hnm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnm
      exact List.contains_iff_mem.mp (List.mem_filter.mp hp).2
    · intro nm hnm
      have hsc : nm ∈ src.map Prod.fst := by
        rw [hsrcFst]
        rcases freeCodeNames'_mem_scope hnm with h1 | ⟨p, hp, hnp⟩
        · exact List.mem_append_left _ h1
        · apply List.mem_append_right
          dsimp only [initJmap] at hp
          have hpBase : p ∈ jenvMapOf jenv := by
            cases isRec with
            | false => exact hp
            | true =>
              rcases List.mem_cons.mp hp with rfl | htl
              · cases hnp
              · exact htl
          obtain ⟨je, hje, rfl⟩ := List.mem_map.mp hpBase
          exact List.mem_flatMap.mpr ⟨je, hje, hnp⟩
      obtain ⟨p, hpAll, rfl⟩ := List.mem_map.mp (hcov nm (Or.inr hsc))
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpAll, List.contains_iff_mem.mpr hnm⟩, rfl⟩

mutual

private theorem freeCodeNamesAcc_eq_poly_C
    (fArg : TVarMap → List Var → Arg → List String)
    (fArgs : TVarMap → List Var → List Arg → List String)
    (fRhs : TVarMap → List Var → Rhs → List String)
    (fAdd : List String → List String → List String)
    (fCode : TVarMap → List Var → List (JoinId × List String) → List String → Code → List String)
    (fAlts : TVarMap → List Var → List (JoinId × List String) → List String → List Alt → List String)
    (fOpt : TVarMap → List Var → List (JoinId × List String) → List String → Option Code → List String)
    (hArg : ∀ vm b a, fArg vm b a = freeArgNames' vm b a)
    (hArgs : ∀ vm b as, fArgs vm b as = freeArgsNames' vm b as)
    (hRhs : ∀ vm b r, fRhs vm b r = freeRhsNames' vm b r)
    (hAdd : ∀ acc xs, fAdd acc xs = addUniqueStrs' acc xs)
    (hCode : ∀ vm b jm acc c, fCode vm b jm acc c = match c with
      | .bind x r k => fCode vm (x :: b) jm (fAdd acc (fRhs vm b r)) k
      | .jp j' ps' isRec' b' k' =>
        let bf := fCode vm (ps' ++ b) (if isRec' then (j', []) :: jm else jm) [] b'
        fCode vm b ((j', bf) :: jm) (fAdd acc bf) k'
      | .jmp j' as => fAdd (fAdd acc ((jm.lookup j').getD [])) (fArgs vm b as)
      | .case x alts d => fOpt vm b jm (fAlts vm b jm (fAdd acc (fArg vm b (.var x))) alts) d
      | .ret a => fAdd acc (fArg vm b a)
      | .tcall _ as => fAdd acc (fArgs vm b as)
      | .trap => acc)
    (hAlts : ∀ vm b jm acc alts, fAlts vm b jm acc alts = match alts with
      | [] => acc
      | .mk _ b' :: rest => fAlts vm b jm (fCode vm b jm acc b') rest)
    (hOpt : ∀ vm b jm acc d, fOpt vm b jm acc d = match d with
      | none => acc
      | some c => fCode vm b jm acc c) :
    ∀ (c : Code) vm b jm acc, fCode vm b jm acc c = freeCodeNamesAcc' vm b jm acc c
  | .bind x r k, vm, b, jm, acc => by
    rw [hCode]; simp only [freeCodeNamesAcc', hAdd, hRhs]
    exact freeCodeNamesAcc_eq_poly_C fArg fArgs fRhs fAdd fCode fAlts fOpt
      hArg hArgs hRhs hAdd hCode hAlts hOpt k vm (x :: b) jm _
  | .jp j' ps' isRec' b' k', vm, b, jm, acc => by
    rw [hCode]; simp only [freeCodeNamesAcc', hAdd]
    rw [freeCodeNamesAcc_eq_poly_C fArg fArgs fRhs fAdd fCode fAlts fOpt
      hArg hArgs hRhs hAdd hCode hAlts hOpt b' vm (ps' ++ b) _ []]
    exact freeCodeNamesAcc_eq_poly_C fArg fArgs fRhs fAdd fCode fAlts fOpt
      hArg hArgs hRhs hAdd hCode hAlts hOpt k' vm b _ _
  | .jmp j' as, vm, b, jm, acc => by rw [hCode]; simp [freeCodeNamesAcc', hAdd, hArgs]
  | .case x alts d, vm, b, jm, acc => by
    rw [hCode]; simp only [freeCodeNamesAcc', hAdd, hArg]
    rw [freeCodeNamesAcc_eq_poly_A fArg fArgs fRhs fAdd fCode fAlts fOpt
      hArg hArgs hRhs hAdd hCode hAlts hOpt alts vm b jm _,
      freeCodeNamesAcc_eq_poly_O fArg fArgs fRhs fAdd fCode fAlts fOpt
      hArg hArgs hRhs hAdd hCode hAlts hOpt d vm b jm _]
  | .ret a, vm, b, jm, acc => by rw [hCode]; simp [freeCodeNamesAcc', hAdd, hArg]
  | .tcall _ as, vm, b, jm, acc => by rw [hCode]; simp [freeCodeNamesAcc', hAdd, hArgs]
  | .trap, vm, b, jm, acc => by rw [hCode]; rfl

private theorem freeCodeNamesAcc_eq_poly_A
    (fArg : TVarMap → List Var → Arg → List String)
    (fArgs : TVarMap → List Var → List Arg → List String)
    (fRhs : TVarMap → List Var → Rhs → List String)
    (fAdd : List String → List String → List String)
    (fCode : TVarMap → List Var → List (JoinId × List String) → List String → Code → List String)
    (fAlts : TVarMap → List Var → List (JoinId × List String) → List String → List Alt → List String)
    (fOpt : TVarMap → List Var → List (JoinId × List String) → List String → Option Code → List String)
    (hArg : ∀ vm b a, fArg vm b a = freeArgNames' vm b a)
    (hArgs : ∀ vm b as, fArgs vm b as = freeArgsNames' vm b as)
    (hRhs : ∀ vm b r, fRhs vm b r = freeRhsNames' vm b r)
    (hAdd : ∀ acc xs, fAdd acc xs = addUniqueStrs' acc xs)
    (hCode : ∀ vm b jm acc c, fCode vm b jm acc c = match c with
      | .bind x r k => fCode vm (x :: b) jm (fAdd acc (fRhs vm b r)) k
      | .jp j' ps' isRec' b' k' =>
        let bf := fCode vm (ps' ++ b) (if isRec' then (j', []) :: jm else jm) [] b'
        fCode vm b ((j', bf) :: jm) (fAdd acc bf) k'
      | .jmp j' as => fAdd (fAdd acc ((jm.lookup j').getD [])) (fArgs vm b as)
      | .case x alts d => fOpt vm b jm (fAlts vm b jm (fAdd acc (fArg vm b (.var x))) alts) d
      | .ret a => fAdd acc (fArg vm b a)
      | .tcall _ as => fAdd acc (fArgs vm b as)
      | .trap => acc)
    (hAlts : ∀ vm b jm acc alts, fAlts vm b jm acc alts = match alts with
      | [] => acc
      | .mk _ b' :: rest => fAlts vm b jm (fCode vm b jm acc b') rest)
    (hOpt : ∀ vm b jm acc d, fOpt vm b jm acc d = match d with
      | none => acc
      | some c => fCode vm b jm acc c) :
    ∀ (alts : List Alt) vm b jm acc, fAlts vm b jm acc alts = freeAltsNamesAcc' vm b jm acc alts
  | [], vm, b, jm, acc => by rw [hAlts]; rfl
  | .mk _ b' :: rest, vm, b, jm, acc => by
    rw [hAlts]; simp only [freeAltsNamesAcc']
    rw [freeCodeNamesAcc_eq_poly_C fArg fArgs fRhs fAdd fCode fAlts fOpt
      hArg hArgs hRhs hAdd hCode hAlts hOpt b' vm b jm acc]
    exact freeCodeNamesAcc_eq_poly_A fArg fArgs fRhs fAdd fCode fAlts fOpt
      hArg hArgs hRhs hAdd hCode hAlts hOpt rest vm b jm _

private theorem freeCodeNamesAcc_eq_poly_O
    (fArg : TVarMap → List Var → Arg → List String)
    (fArgs : TVarMap → List Var → List Arg → List String)
    (fRhs : TVarMap → List Var → Rhs → List String)
    (fAdd : List String → List String → List String)
    (fCode : TVarMap → List Var → List (JoinId × List String) → List String → Code → List String)
    (fAlts : TVarMap → List Var → List (JoinId × List String) → List String → List Alt → List String)
    (fOpt : TVarMap → List Var → List (JoinId × List String) → List String → Option Code → List String)
    (hArg : ∀ vm b a, fArg vm b a = freeArgNames' vm b a)
    (hArgs : ∀ vm b as, fArgs vm b as = freeArgsNames' vm b as)
    (hRhs : ∀ vm b r, fRhs vm b r = freeRhsNames' vm b r)
    (hAdd : ∀ acc xs, fAdd acc xs = addUniqueStrs' acc xs)
    (hCode : ∀ vm b jm acc c, fCode vm b jm acc c = match c with
      | .bind x r k => fCode vm (x :: b) jm (fAdd acc (fRhs vm b r)) k
      | .jp j' ps' isRec' b' k' =>
        let bf := fCode vm (ps' ++ b) (if isRec' then (j', []) :: jm else jm) [] b'
        fCode vm b ((j', bf) :: jm) (fAdd acc bf) k'
      | .jmp j' as => fAdd (fAdd acc ((jm.lookup j').getD [])) (fArgs vm b as)
      | .case x alts d => fOpt vm b jm (fAlts vm b jm (fAdd acc (fArg vm b (.var x))) alts) d
      | .ret a => fAdd acc (fArg vm b a)
      | .tcall _ as => fAdd acc (fArgs vm b as)
      | .trap => acc)
    (hAlts : ∀ vm b jm acc alts, fAlts vm b jm acc alts = match alts with
      | [] => acc
      | .mk _ b' :: rest => fAlts vm b jm (fCode vm b jm acc b') rest)
    (hOpt : ∀ vm b jm acc d, fOpt vm b jm acc d = match d with
      | none => acc
      | some c => fCode vm b jm acc c) :
    ∀ (d : Option Code) vm b jm acc, fOpt vm b jm acc d = freeOptNamesAcc' vm b jm acc d
  | none, vm, b, jm, acc => by rw [hOpt]; rfl
  | some c, vm, b, jm, acc => by
    rw [hOpt]
    exact freeCodeNamesAcc_eq_poly_C fArg fArgs fRhs fAdd fCode fAlts fOpt
      hArg hArgs hRhs hAdd hCode hAlts hOpt c vm b jm acc

end

/-- Polymorphic proof that `TypedLower.freeCodeNames` equals `freeCodeNames'`. -/
private theorem freeCodeNames_eq_poly
    (fFree : TVarMap → List Var → List (JoinId × List String) → Code → List String)
    (fCode : TVarMap → List Var → List (JoinId × List String) → List String → Code → List String)
    (fAlts : TVarMap → List Var → List (JoinId × List String) → List String → List Alt → List String)
    (fOpt : TVarMap → List Var → List (JoinId × List String) → List String → Option Code → List String)
    (fAdd : List String → List String → List String)
    (fRhs : TVarMap → List Var → Rhs → List String)
    (fArgs : TVarMap → List Var → List Arg → List String)
    (fArg : TVarMap → List Var → Arg → List String)
    (hFree : ∀ vm b jm c, fFree vm b jm c = fCode vm b jm [] c)
    (hCode : ∀ vm b jm acc c, fCode vm b jm acc c = match c with
      | .bind x r k => fCode vm (x :: b) jm (fAdd acc (fRhs vm b r)) k
      | .jp j' ps' isRec' b' k' =>
        let bf := fCode vm (ps' ++ b) (if isRec' then (j', []) :: jm else jm) [] b'
        fCode vm b ((j', bf) :: jm) (fAdd acc bf) k'
      | .jmp j' as => fAdd (fAdd acc ((jm.lookup j').getD [])) (fArgs vm b as)
      | .case x alts d => fOpt vm b jm (fAlts vm b jm (fAdd acc (fArg vm b (.var x))) alts) d
      | .ret a => fAdd acc (fArg vm b a)
      | .tcall _ as => fAdd acc (fArgs vm b as)
      | .trap => acc)
    (hAlts : ∀ vm b jm acc alts, fAlts vm b jm acc alts = match alts with
      | [] => acc
      | .mk _ b' :: rest => fAlts vm b jm (fCode vm b jm acc b') rest)
    (hOpt : ∀ vm b jm acc d, fOpt vm b jm acc d = match d with
      | none => acc
      | some c => fCode vm b jm acc c)
    (hAdd : ∀ acc xs, fAdd acc xs = addUniqueStrs' acc xs)
    (hRhs : ∀ vm b r, fRhs vm b r = match r with
      | .arg a => fArg vm b a
      | .ctor _ as | .prim _ as | .call _ as => fArgs vm b as
      | .proj x _ _ => fArg vm b (.var x))
    (hArgs : ∀ vm b as, fArgs vm b as = as.flatMap (fArg vm b))
    (hArg : ∀ vm b a, fArg vm b a = freeArgNames' vm b a) :
    ∀ vm b jm c, fFree vm b jm c = freeCodeNames' vm b jm c := by
  have hArgs' : ∀ vm b as, fArgs vm b as = freeArgsNames' vm b as := by
    intro vm b as; rw [hArgs]; unfold freeArgsNames'; congr 1; funext a; exact hArg vm b a
  have hRhs' : ∀ vm b r, fRhs vm b r = freeRhsNames' vm b r := by
    intro vm b r; rw [hRhs]; cases r <;> simp [freeRhsNames', hArg, hArgs']
  intro vm b jm c
  rw [hFree]
  exact freeCodeNamesAcc_eq_poly_C fArg fArgs fRhs fAdd fCode fAlts fOpt
    hArg hArgs' hRhs' hAdd hCode hAlts hOpt c vm b jm []

private theorem bindTVm_mem_fwd : ∀ {vm : TVarMap} {ps : List Var} {nrs : List (String × Rep)}
    {p : Var × String × Rep}, p ∈ bindTVm vm ps nrs →
    p ∈ vm ∨ ∃ x ∈ ps, ∃ nr ∈ nrs, p = (x, nr)
  | _, [], _, _, hm => Or.inl hm
  | _, _ :: _, [], _, hm => Or.inl hm
  | vm, x :: xs, nr :: nrs, p, hm => by
    rcases bindTVm_mem_fwd (vm := (x, nr) :: vm) hm with h1 | ⟨y, hy, q, hq, rfl⟩
    · rcases List.mem_cons.mp h1 with rfl | hvm
      · exact Or.inr ⟨x, List.mem_cons_self, nr, List.mem_cons_self, rfl⟩
      · exact Or.inl hvm
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, q, List.mem_cons_of_mem _ hq, rfl⟩

private theorem lookup_jenvMapOf_of_find? {jenv : List TJEntry} {j : JoinId} {ji : TJEntry}
    (hf : jenv.find? (·.id == j) = some ji) :
    (jenvMapOf jenv).lookup j = some (ji.capVars.map Prod.fst) := by
  induction jenv with
  | nil => simp at hf
  | cons hd tl ih =>
    simp only [List.find?_cons] at hf
    by_cases hEq : (hd.id == j) = true
    · simp only [hEq, Option.some.injEq] at hf; subst hf
      have hEq' : (j == hd.id) = true := beq_iff_eq.mpr (beq_iff_eq.mp hEq).symm
      simp [jenvMapOf, List.lookup, hEq']
    · have hEqf : (hd.id == j) = false := Bool.eq_false_iff.mpr hEq
      have hEqf' : (j == hd.id) = false := beq_false_of_ne (fun h => hEq (beq_iff_eq.mpr h.symm))
      simp only [hEqf] at hf
      simp only [jenvMapOf, List.map_cons, List.lookup, hEqf']
      exact ih hf

private theorem lookup_bindTVm_inv :
    ∀ {vm : TVarMap} {ps : List Var} {pns : List String} {rs : List Rep}
      {y : Var} {ny : String} {ry : Rep},
      ps.length = pns.length → pns.length = rs.length →
      (bindTVm vm ps (pns.zip rs)).lookup y = some (ny, ry) →
      (y ∈ ps ∧ ny ∈ pns) ∨ (y ∉ ps ∧ vm.lookup y = some (ny, ry))
  | vm, [], [], [], _, _, _, _, _, hl => Or.inr ⟨by simp, hl⟩
  | vm, p :: pt, pn :: pnt, r :: rt, y, ny, ry, h1, h2, hl => by
    simp only [List.zip_cons_cons, bindTVm] at hl
    rcases lookup_bindTVm_inv (Nat.succ.inj h1) (Nat.succ.inj h2) hl with ⟨hy, hny⟩ | ⟨hni, hl'⟩
    · exact Or.inl ⟨List.mem_cons_of_mem _ hy, List.mem_cons_of_mem _ hny⟩
    · by_cases hyp : y = p
      · subst hyp
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl'
        exact Or.inl ⟨List.mem_cons_self, hl'.1 ▸ List.mem_cons_self⟩
      · simp only [List.lookup, beq_false_of_ne hyp] at hl'
        exact Or.inr ⟨by simp [hyp, hni], hl'⟩

end FreeNamesPure

/-! ### Section 3B.3 — Disjoint Environment Insertion, `LocalValOk` & `ScopeCovered` -/

section EnvAndScope

variable {F : Type} [Field F] [DecidableEq F]

private theorem find?_prepend_disjoint {α : Type*} {pfx extra loc0 : List (String × α)}
    {x : String} {v : α}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst)
    (hfind : (pfx ++ loc0).find? (·.1 == x) = some (x, v)) :
    (pfx ++ (extra ++ loc0)).find? (·.1 == x) = some (x, v) := by
  rw [List.find?_append] at hfind ⊢
  cases hp : pfx.find? (·.1 == x) with
  | some p =>
    simp only [hp, Option.some_or] at hfind ⊢
    exact hfind
  | none =>
    simp only [hp, Option.none_or] at hfind ⊢
    have hxMem : x ∈ loc0.map Prod.fst :=
      List.mem_map.mpr ⟨(x, v), List.mem_of_find?_eq_some hfind, rfl⟩
    have hnoneExtra : extra.find? (·.1 == x) = none := by
      rw [List.find?_eq_none]
      intro p hp
      simp only [beq_iff_eq]
      intro heq
      exact hdisj p hp (heq ▸ hxMem)
    rw [List.find?_append, hnoneExtra]
    exact hfind

mutual

private theorem evalExprN_prepend_disjoint_aux {world : World F} {d : Nat} {types : Types}
    {extra loc0 : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst) :
    ∀ {loc : Environment F Nat} {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F},
      EvalExprN world d types loc e h r h' →
      ∀ {pfx : Environment F Nat}, loc = pfx ++ loc0 →
      EvalExprN world d types (pfx ++ (extra ++ loc0)) e h r h'
  | _, _, _, _, _, .literal, _, _ => .literal
  | _, _, _, _, _, .var hfind, _, hEq => .var (find?_prepend_disjoint hdisj (hEq ▸ hfind))
  | _, _, _, _, _, .global hl hi ev, _, _ => .global hl hi ev
  | _, _, _, _, _, .tuple xs, _, hEq => .tuple (evalArgsN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, .array xs, _, hEq => .array (evalArgsN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, .repeat x, _, hEq => .repeat (evalExprN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, .index x hp, _, hEq => .index (evalExprN_prepend_disjoint_aux hdisj x hEq) hp
  | _, _, _, _, _, .slice x hs, _, hEq => .slice (evalExprN_prepend_disjoint_aux hdisj x hEq) hs
  | _, _, _, _, _, .builtin xs ha, _, hEq => .builtin (evalArgsN_prepend_disjoint_aux hdisj xs hEq) ha
  | _, _, _, _, _, .update xs ha, _, hEq => .update (evalArgsN_prepend_disjoint_aux hdisj xs hEq) ha
  | _, _, _, _, _, .record xs, _, hEq => .record (evalArgsN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, .member x hp, _, hEq => .member (evalExprN_prepend_disjoint_aux hdisj x hEq) hp
  | _, _, _, _, _, .construct xs, _, hEq => .construct (evalArgsN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, .constructAs xs, _, hEq => .constructAs (evalArgsN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, .project x hp, _, hEq => .project (evalExprN_prepend_disjoint_aux hdisj x hEq) hp
  | _, _, _, _, _, .letValue (bindings := binds) evV hmp evB, pfx, hEq =>
    .letValue (evalExprN_prepend_disjoint_aux hdisj evV hEq) hmp (by
      rw [← List.append_assoc]
      exact evalExprN_prepend_disjoint_aux hdisj evB (by rw [hEq, List.append_assoc]))
  | _, _, _, _, _, .store x, _, hEq => .store (evalExprN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, .load x hl, _, hEq => .load (evalExprN_prepend_disjoint_aux hdisj x hEq) hl
  | _, _, _, _, _, .hint x ht, _, hEq => .hint (evalExprN_prepend_disjoint_aux hdisj x hEq) ht
  | _, _, _, _, _, .neg x hop, _, hEq => .neg (evalExprN_prepend_disjoint_aux hdisj x hEq) hop
  | _, _, _, _, _, .binary l r hop, _, hEq =>
    .binary (evalExprN_prepend_disjoint_aux hdisj l hEq) (evalExprN_prepend_disjoint_aux hdisj r hEq) hop
  | _, _, _, _, _, .call hlt args evFn, _, hEq =>
    .call hlt (evalArgsN_prepend_disjoint_aux hdisj args hEq) evFn
  | _, _, _, _, _, .matchValue (bindings := binds) evS hsel evArm, pfx, hEq =>
    .matchValue (evalExprN_prepend_disjoint_aux hdisj evS hEq) hsel (by
      rw [← List.append_assoc]
      exact evalExprN_prepend_disjoint_aux hdisj evArm (by rw [hEq, List.append_assoc]))
  | _, _, _, _, _, .block b, _, hEq => .block (evalExprN_prepend_disjoint_aux hdisj b hEq)
  | _, _, _, _, _, .blockExit b, _, hEq => .blockExit (evalExitN_prepend_disjoint_aux hdisj b hEq)

private theorem evalArgsN_prepend_disjoint_aux {world : World F} {d : Nat} {types : Types}
    {extra loc0 : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst) :
    ∀ {loc : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgsN world d types loc es h vs h' →
      ∀ {pfx : Environment F Nat}, loc = pfx ++ loc0 →
      EvalArgsN world d types (pfx ++ (extra ++ loc0)) es h vs h'
  | _, _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, _, .cons hd tl, _, hEq =>
    .cons (evalExprN_prepend_disjoint_aux hdisj hd hEq) (evalArgsN_prepend_disjoint_aux hdisj tl hEq)

private theorem evalExitN_prepend_disjoint_aux {world : World F} {d : Nat} {types : Types}
    {extra loc0 : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst) :
    ∀ {loc : Environment F Nat} {e : Aiur.Generic.Expr F} {h h' : Heap F}
      {tgt : ExitTarget} {r : SourceValue F},
      EvalExitN world d types loc e h tgt r h' →
      ∀ {pfx : Environment F Nat}, loc = pfx ++ loc0 →
      EvalExitN world d types (pfx ++ (extra ++ loc0)) e h tgt r h'
  | _, _, _, _, _, _, .exit x, _, hEq => .exit (evalExprN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .exitPayload x, _, hEq => .exitPayload (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromBlock hne x, _, hEq => .fromBlock hne (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromGlobal hl hi x, _, _ => .fromGlobal hl hi x
  | _, _, _, _, _, _, .fromTuple xs, _, hEq => .fromTuple (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromArray xs, _, hEq => .fromArray (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromRepeat x, _, hEq => .fromRepeat (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromIndex x, _, hEq => .fromIndex (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromSlice x, _, hEq => .fromSlice (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromBuiltin xs, _, hEq => .fromBuiltin (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromUpdate xs, _, hEq => .fromUpdate (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromRecord xs, _, hEq => .fromRecord (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromMember x, _, hEq => .fromMember (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromConstruct xs, _, hEq => .fromConstruct (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromConstructAs xs, _, hEq => .fromConstructAs (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromProject x, _, hEq => .fromProject (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromLetValue x, _, hEq => .fromLetValue (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .letBody (bindings := binds) evV hmp evB, pfx, hEq =>
    .letBody (evalExprN_prepend_disjoint_aux hdisj evV hEq) hmp (by
      rw [← List.append_assoc]
      exact evalExitN_prepend_disjoint_aux hdisj evB (by rw [hEq, List.append_assoc]))
  | _, _, _, _, _, _, .fromStore x, _, hEq => .fromStore (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromLoad x, _, hEq => .fromLoad (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromHint x, _, hEq => .fromHint (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromNeg x, _, hEq => .fromNeg (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .binaryLeft x, _, hEq => .binaryLeft (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .binaryRight l r, _, hEq =>
    .binaryRight (evalExprN_prepend_disjoint_aux hdisj l hEq) (evalExitN_prepend_disjoint_aux hdisj r hEq)
  | _, _, _, _, _, _, .fromCall xs, _, hEq => .fromCall (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromMatchValue x, _, hEq => .fromMatchValue (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .matchBody (bindings := binds) evS hsel evArm, pfx, hEq =>
    .matchBody (evalExprN_prepend_disjoint_aux hdisj evS hEq) hsel (by
      rw [← List.append_assoc]
      exact evalExitN_prepend_disjoint_aux hdisj evArm (by rw [hEq, List.append_assoc]))

private theorem evalArgsExitN_prepend_disjoint_aux {world : World F} {d : Nat} {types : Types}
    {extra loc0 : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst) :
    ∀ {loc : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {tgt : ExitTarget} {r : SourceValue F},
      EvalArgsExitN world d types loc es h tgt r h' →
      ∀ {pfx : Environment F Nat}, loc = pfx ++ loc0 →
      EvalArgsExitN world d types (pfx ++ (extra ++ loc0)) es h tgt r h'
  | _, _, _, _, _, _, .head x, _, hEq => .head (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .tail hd tl, _, hEq =>
    .tail (evalExprN_prepend_disjoint_aux hdisj hd hEq) (evalArgsExitN_prepend_disjoint_aux hdisj tl hEq)

end

/-- **Disjoint-Prefix Congruence for `EvalExprN`**: prepending fresh bindings `extra`
whose names are disjoint from `loc0.map Prod.fst` preserves ANY `EvalExprN` derivation
at identical depth `d`, result `r`, and heap `h'`. -/
theorem evalExprN_prepend_disjoint {world : World F} {d : Nat} {types : Types}
    {extra loc0 : Environment F Nat} {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst)
    (ev : EvalExprN world d types loc0 e h r h') :
    EvalExprN world d types (extra ++ loc0) e h r h' :=
  evalExprN_prepend_disjoint_aux hdisj ev (pfx := []) rfl

/-- Structural well-typedness and enum well-formedness of a runtime local binding
`(nm, r)` in `locals` (heap-independent!). -/
def LocalValOk (P : Program) (cert : ShapeCert) (feat : Features)
    (enums : String → Option Aiur.EnumDecl) (locals : Environment F Nat)
    (nm : String) (r : Rep) : Prop :=
  ∀ w, locals.find? (·.1 == nm) = some (nm, w) →
    w.type = repCoreTy P cert feat r ∧ Generic.wellFormed enums w = true

/-- All entries in `vm` and `jenv.capVars` satisfy `LocalValOk`. -/
def ScopeValsOk (P : Program) (cert : ShapeCert) (feat : Features)
    (enums : String → Option Aiur.EnumDecl) (vm : TVarMap) (jenv : List TJEntry)
    (locals : Environment F Nat) : Prop :=
  (∀ p ∈ vm, LocalValOk P cert feat enums locals p.2.1 p.2.2) ∧
  (∀ je ∈ jenv, ∀ q ∈ je.capVars, LocalValOk P cert feat enums locals q.1 q.2)

omit [Field F] [DecidableEq F] in
private theorem localValOk_cons_ne {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {locals : Environment F Nat}
    {nm0 nm : String} {w0 : SourceValue F} {r : Rep}
    (hne : nm0 ≠ nm) (h : LocalValOk P cert feat enums locals nm r) :
    LocalValOk P cert feat enums ((nm0, w0) :: locals) nm r := by
  intro w hfind
  simp only [List.find?_cons, beq_false_of_ne hne] at hfind
  exact h w hfind

omit [Field F] [DecidableEq F] in
private theorem scopeValsOk_cons_unused {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {nm0 : String} {w0 : SourceValue F}
    (hvmF : nm0 ∉ vm.map fun p => p.2.1)
    (hjF : nm0 ∉ jenv.flatMap fun je => je.capVars.map Prod.fst)
    (hs : ScopeValsOk P cert feat enums vm jenv locals) :
    ScopeValsOk P cert feat enums vm jenv ((nm0, w0) :: locals) := by
  refine ⟨fun p hp => localValOk_cons_ne ?_ (hs.1 p hp),
          fun je hje q hq => localValOk_cons_ne ?_ (hs.2 je hje q hq)⟩
  · intro heq; exact hvmF (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro heq; exact hjF (heq ▸ List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)

omit [Field F] [DecidableEq F] in
private theorem scopeValsOk_cons_bind {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {x : Var} {nx : String} {rx : Rep} {w1 : SourceValue F}
    (hvmF : nx ∉ vm.map fun p => p.2.1)
    (hjF : nx ∉ jenv.flatMap fun je => je.capVars.map Prod.fst)
    (hty : w1.type = repCoreTy P cert feat rx)
    (hwf : Generic.wellFormed enums w1 = true)
    (hs : ScopeValsOk P cert feat enums vm jenv locals) :
    ScopeValsOk P cert feat enums ((x, nx, rx) :: vm) jenv ((nx, w1) :: locals) := by
  have hbase := scopeValsOk_cons_unused (w0 := w1) hvmF hjF hs
  refine ⟨fun p hp => ?_, hbase.2⟩
  rcases List.mem_cons.mp hp with rfl | htl
  · intro w hfind
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfind
    obtain ⟨_, rfl⟩ := hfind
    exact ⟨hty, hwf⟩
  · exact hbase.1 p htl

omit [Field F] [DecidableEq F] in
private theorem evalCapArgs_types_wellFormed {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {locals : Environment F Nat} :
    ∀ {capVars : List (String × Rep)} {capWs : List (SourceValue F)},
      (∀ q ∈ capVars, LocalValOk P cert feat enums locals q.1 q.2) →
      EvalCapArgs locals (capVars.map Prod.fst) capWs →
      capWs.map Value.type = capVars.map (fun q => repCoreTy P cert feat q.2) ∧
      (capWs.map (Generic.wellFormed enums)).all id = true
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | (nm, r) :: rest, w :: ws, hok, ⟨hfind, htl⟩ => by
    obtain ⟨hty, hwf⟩ := hok (nm, r) List.mem_cons_self w hfind
    obtain ⟨htys, hwfs⟩ := evalCapArgs_types_wellFormed
      (fun q hq => hok q (List.mem_cons_of_mem _ hq)) htl
    exact ⟨by simp [hty, htys], by simp [hwf, hwfs]⟩

private theorem find?_zip_append_left_of_not_mem {α : Type*} {base extra : List (String × α)}
    {nm : String} {v : α}
    (hni : nm ∉ extra.map Prod.fst)
    (hfind : (base ++ extra).find? (·.1 == nm) = some (nm, v)) :
    base.find? (·.1 == nm) = some (nm, v) := by
  rw [List.find?_append] at hfind
  cases hb : base.find? (·.1 == nm) with
  | some p =>
    simp only [hb, Option.some_or] at hfind
    exact hfind
  | none =>
    simp only [hb, Option.none_or] at hfind
    exfalso
    exact hni (List.mem_map.mpr ⟨(nm, v), List.mem_of_find?_eq_some hfind, rfl⟩)

private theorem find?_zip_append_right_of_not_mem {α : Type*} {base extra : List (String × α)}
    {nm : String} {v : α}
    (hni : nm ∉ base.map Prod.fst)
    (hfind : (base ++ extra).find? (·.1 == nm) = some (nm, v)) :
    extra.find? (·.1 == nm) = some (nm, v) := by
  have hb : base.find? (·.1 == nm) = none := by
    rw [List.find?_eq_none]
    intro p hp; simp only [beq_iff_eq]; intro heq
    exact hni (List.mem_map.mpr ⟨p, hp, heq⟩)
  rw [List.find?_append, hb, Option.none_or] at hfind
  exact hfind

omit [Field F] [DecidableEq F] in
private theorem localValOk_of_capZip_append {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {locals : Environment F Nat}
    {capNames : List String} {capWs : List (SourceValue F)} {extra : Environment F Nat}
    {nm : String} {r : Rep}
    (hnd : capNames.Nodup)
    (hcap : EvalCapArgs locals capNames capWs)
    (hni : nm ∉ extra.map Prod.fst)
    (h : LocalValOk P cert feat enums locals nm r) :
    LocalValOk P cert feat enums (capNames.zip capWs ++ extra) nm r := by
  intro w hfind
  have hbase := find?_zip_append_left_of_not_mem hni hfind
  have hmem : nm ∈ capNames := (List.of_mem_zip (List.mem_of_find?_eq_some hbase)).1
  rw [find?_eq_of_evalCapArgs hnd hcap hmem] at hbase
  exact h w hbase

omit [DecidableEq F] in
private theorem localValOk_zip_pns {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {h : Heap F} {d : Demand}
    (he : EnumsMatchLowered P cert feat d enums)
    (hdataObj : ∀ did D, validData P cert did = true → cert.data? did = some D →
      ∀ c fl, (c, fl) ∈ D.ctors → ∀ sh ∈ fl, repOf P cert feat sh = .obj → d.needObj = true) :
    ∀ {pns : List String} {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      pns.length = rs.length → pns.Nodup →
      (∀ r ∈ rs, r = .obj → d.needObj = true) →
      (∀ r ∈ rs, ∀ did, r = .data did → validData P cert did = true) →
      TVRs P cert feat h rs vs ws →
      ∀ nr ∈ pns.zip rs, LocalValOk P cert feat enums (pns.zip ws) nr.1 nr.2
  | [], [], [], [], _, _, _, _, .nil, _, hm => by cases hm
  | pn :: pnt, r :: rtl, v :: vtl, w :: wtl, hlen, hnd, hobj, hvd, .cons htvr htl, nr, hm => by
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · intro w' hfind
      simp only [List.zip_cons_cons, List.find?_cons, beq_self_eq_true,
        Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨_, rfl⟩ := hfind
      exact ⟨TVR_type_eq htvr,
        TVR_wellFormed he hdataObj (hobj r List.mem_cons_self) (hvd r List.mem_cons_self) htvr⟩
    · have hne : pn ≠ nr.1 := fun heq => hnd.1 (heq ▸ (List.of_mem_zip hrest).1)
      have hih := localValOk_zip_pns he hdataObj (Nat.succ.inj hlen) hnd.2
        (fun r' hr' => hobj r' (List.mem_cons_of_mem _ hr'))
        (fun r' hr' => hvd r' (List.mem_cons_of_mem _ hr')) htl nr hrest
      exact localValOk_cons_ne hne hih

/-- Unified forward scope-coverage invariant handling BOTH `filterJpCaptures = true`
and `filterJpCaptures = false`! -/
def ScopeCovered (filterCaps : Bool) (vm : TVarMap) (jenv : List TJEntry)
    (locals : Environment F Nat) (c : Code) : Prop :=
  if filterCaps then
    ∀ nm ∈ freeCodeNames' vm [] (jenvMapOf jenv) c, LocalsBound locals nm
  else
    (∀ nm ∈ vm.map (fun p => p.2.1), LocalsBound locals nm) ∧
    (∀ nm ∈ jenv.flatMap (fun je => je.capVars.map Prod.fst), LocalsBound locals nm)

omit [Field F] [DecidableEq F] in
private theorem localsBound_cons {locals : Environment F Nat} {nm0 nm : String} {w0 : SourceValue F}
    (h : LocalsBound locals nm) : LocalsBound ((nm0, w0) :: locals) nm := by
  by_cases heq : nm0 = nm
  · subst heq; exact ⟨w0, by simp⟩
  · obtain ⟨w, hfind⟩ := h
    exact ⟨w, by simp [beq_false_of_ne heq, hfind]⟩

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_cons_unused {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {c : Code} {nm0 : String} {w0 : SourceValue F}
    (h : ScopeCovered fc vm jenv locals c) :
    ScopeCovered fc vm jenv ((nm0, w0) :: locals) c := by
  unfold ScopeCovered at h ⊢
  cases fc with
  | true => exact fun nm hnm => localsBound_cons (h nm hnm)
  | false => exact ⟨fun nm hnm => localsBound_cons (h.1 nm hnm),
                    fun nm hnm => localsBound_cons (h.2 nm hnm)⟩

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_of_allVm {fc : Bool} {vm : TVarMap}
    {locals : Environment F Nat} {c : Code}
    (h : ∀ nm ∈ vm.map (fun p => p.2.1), LocalsBound locals nm) :
    ScopeCovered fc vm [] locals c := by
  unfold ScopeCovered
  cases fc with
  | true =>
    intro nm hnm
    rcases freeCodeNames'_mem_scope hnm with h1 | ⟨p, hp, _⟩
    · exact h nm h1
    · simp [jenvMapOf] at hp
  | false => exact ⟨h, fun _ hm => by simp at hm⟩

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_bind_rhs {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {x : Var} {r : Rhs} {k : Code}
    (h : ScopeCovered fc vm jenv locals (.bind x r k)) :
    RhsCovered vm locals r := by
  have hArg : ∀ a, (∀ nm ∈ freeArgNames' vm [] a, LocalsBound locals nm) →
      ArgCovered vm locals a := by
    intro a ha
    cases a with
    | var y =>
      intro ny ry hl
      exact ha ny (by simp [freeArgNames', hl])
    | lit _ | erased => trivial
  have hArgs : ∀ as, (∀ nm ∈ freeArgsNames' vm [] as, LocalsBound locals nm) →
      ArgsCovered vm locals as := by
    intro as has a haMem
    exact hArg a (fun nm hnm => has nm (List.mem_flatMap.mpr ⟨a, haMem, hnm⟩))
  unfold ScopeCovered at h
  cases fc with
  | true =>
    have hr : ∀ nm ∈ freeRhsNames' vm [] r, LocalsBound locals nm := by
      intro nm hnm
      apply h nm
      simp only [freeCodeNames', freeCodeNamesAcc']
      rw [mem_freeCodeNamesAcc'_iff, mem_addUniqueStrs']
      exact Or.inl (Or.inr hnm)
    cases r with
    | arg a => exact hArg a hr
    | ctor _ as | prim _ as | call _ as => exact hArgs as hr
    | proj y _ _ => exact hArg (.var y) hr
  | false =>
    have hAll : ∀ a, ArgCovered vm locals a := by
      intro a; cases a with
      | var y => intro ny ry hl; exact h.1 ny (List.mem_map.mpr ⟨(y, (ny, ry)), mem_of_lookup_eq_some_fwd hl, rfl⟩)
      | lit _ | erased => trivial
    cases r with
    | arg a => exact hAll a
    | ctor _ as | prim _ as | call _ as => exact fun a _ => hAll a
    | proj y _ _ => exact hAll (.var y)

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_bind_cont {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {x : Var} {r : Rhs} {k : Code}
    {nx : String} {rx : Rep} {w1 : SourceValue F}
    (h : ScopeCovered fc vm jenv locals (.bind x r k)) :
    ScopeCovered fc ((x, nx, rx) :: vm) jenv ((nx, w1) :: locals) k := by
  unfold ScopeCovered at h ⊢
  cases fc with
  | true =>
    intro nm hnm
    have hsub := freeCodeNames'_sub k (vm1 := (x, nx, rx) :: vm) (vm2 := vm)
      (bound1 := []) (bound2 := [x]) (jmap1 := jenvMapOf jenv) (jmap2 := jenvMapOf jenv)
      (extra := fun s => s = nx)
      (fun y ny ry _ hl => by
        by_cases hyx : y = x
        · subst hyx
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
          exact Or.inl hl.1.symm
        · simp only [List.lookup, beq_false_of_ne hyx] at hl
          exact Or.inr ⟨by simp [hyx], ry, hl⟩)
      (fun _ _ h0 => Or.inr h0) nm hnm
    rcases hsub with rfl | h2
    · exact ⟨w1, by simp⟩
    · apply localsBound_cons
      apply h nm
      simp only [freeCodeNames', freeCodeNamesAcc']
      rw [mem_freeCodeNamesAcc'_iff]
      exact Or.inr h2
  | false =>
    refine ⟨fun nm hnm => ?_, fun nm hnm => localsBound_cons (h.2 nm hnm)⟩
    rcases List.mem_cons.mp hnm with rfl | htl
    · exact ⟨w1, by simp⟩
    · exact localsBound_cons (h.1 nm htl)

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_ret {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {a : Arg}
    (h : ScopeCovered fc vm jenv locals (.ret a)) :
    ArgCovered vm locals a := by
  unfold ScopeCovered at h
  cases fc with
  | true =>
    cases a with
    | var y =>
      intro ny ry hl
      exact h ny (by simp [freeCodeNames', freeCodeNamesAcc', freeArgNames', mem_addUniqueStrs', hl])
    | lit _ | erased => trivial
  | false =>
    cases a with
    | var y => intro ny ry hl; exact h.1 ny (List.mem_map.mpr ⟨(y, (ny, ry)), mem_of_lookup_eq_some_fwd hl, rfl⟩)
    | lit _ | erased => trivial

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_tcall {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {g : FunId} {as : List Arg}
    (h : ScopeCovered fc vm jenv locals (.tcall g as)) :
    ArgsCovered vm locals as := by
  unfold ScopeCovered at h
  cases fc with
  | true =>
    intro a haMem
    cases a with
    | var y =>
      intro ny ry hl
      apply h ny
      simp only [freeCodeNames', freeCodeNamesAcc', mem_addUniqueStrs', List.not_mem_nil, false_or]
      exact List.mem_flatMap.mpr ⟨.var y, haMem, by simp [freeArgNames', hl]⟩
    | lit _ | erased => trivial
  | false =>
    intro a _
    cases a with
    | var y => intro ny ry hl; exact h.1 ny (List.mem_map.mpr ⟨(y, (ny, ry)), mem_of_lookup_eq_some_fwd hl, rfl⟩)
    | lit _ | erased => trivial

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_jmp {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {j : JoinId} {as : List Arg} {ji : TJEntry}
    (hf : jenv.find? (·.id == j) = some ji)
    (h : ScopeCovered fc vm jenv locals (.jmp j as)) :
    ArgsCovered vm locals as ∧ ∀ nm ∈ ji.capVars.map Prod.fst, LocalsBound locals nm := by
  unfold ScopeCovered at h
  cases fc with
  | true =>
    constructor
    · intro a haMem
      cases a with
      | var y =>
        intro ny ry hl
        apply h ny
        simp only [freeCodeNames', freeCodeNamesAcc', mem_addUniqueStrs', List.not_mem_nil, false_or]
        exact Or.inr (List.mem_flatMap.mpr ⟨.var y, haMem, by simp [freeArgNames', hl]⟩)
      | lit _ | erased => trivial
    · intro nm hnm
      apply h nm
      simp only [freeCodeNames', freeCodeNamesAcc', mem_addUniqueStrs', List.not_mem_nil, false_or]
      rw [lookup_jenvMapOf_of_find? hf]
      exact Or.inl hnm
  | false =>
    refine ⟨fun a _ => ?_, fun nm hnm =>
      h.2 nm (List.mem_flatMap.mpr ⟨ji, List.mem_of_find?_eq_some hf, hnm⟩)⟩
    cases a with
    | var y => intro ny ry hl; exact h.1 ny (List.mem_map.mpr ⟨(y, (ny, ry)), mem_of_lookup_eq_some_fwd hl, rfl⟩)
    | lit _ | erased => trivial

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_case_scrut {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {x : Var} {alts : List Alt} {d : Option Code}
    {nx : String} {rx : Rep}
    (hl : vm.lookup x = some (nx, rx))
    (h : ScopeCovered fc vm jenv locals (.case x alts d)) :
    LocalsBound locals nx := by
  unfold ScopeCovered at h
  cases fc with
  | true =>
    apply h nx
    simp only [freeCodeNames', freeCodeNamesAcc']
    rw [mem_freeOptNamesAcc'_iff, mem_freeAltsNamesAcc'_iff, mem_addUniqueStrs']
    left; left; right
    simp [freeArgNames', hl]
  | false =>
    exact h.1 nx (List.mem_map.mpr ⟨(x, (nx, rx)), mem_of_lookup_eq_some_fwd hl, rfl⟩)

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_case_alt {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {x : Var} {alts : List Alt} {d : Option Code}
    {k : CtorKey} {b : Code} (hmem : Alt.mk k b ∈ alts)
    (h : ScopeCovered fc vm jenv locals (.case x alts d)) :
    ScopeCovered fc vm jenv locals b := by
  unfold ScopeCovered at h ⊢
  cases fc with
  | true =>
    intro nm hnm
    apply h nm
    simp only [freeCodeNames', freeCodeNamesAcc']
    rw [mem_freeOptNamesAcc'_iff, mem_freeAltsNamesAcc'_iff]
    left; right
    have go : ∀ as : List Alt, Alt.mk k b ∈ as → nm ∈ freeCodeNames' vm [] (jenvMapOf jenv) b →
        nm ∈ freeAltsNamesAcc' vm [] (jenvMapOf jenv) [] as := by
      intro as has h0
      induction as with
      | nil => cases has
      | cons hd tl ih =>
        cases hd with | mk k' b' =>
        simp only [freeAltsNamesAcc']
        rw [mem_freeAltsNamesAcc'_iff]
        rcases List.mem_cons.mp has with hEq | htl
        · cases hEq; exact Or.inl h0
        · exact Or.inr (ih htl)
    exact go alts hmem hnm
  | false => exact h

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_case_opt {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {x : Var} {alts : List Alt} {dc : Code}
    (h : ScopeCovered fc vm jenv locals (.case x alts (some dc))) :
    ScopeCovered fc vm jenv locals dc := by
  unfold ScopeCovered at h ⊢
  cases fc with
  | true =>
    intro nm hnm
    apply h nm
    simp only [freeCodeNames', freeCodeNamesAcc']
    rw [mem_freeOptNamesAcc'_iff]
    exact Or.inr hnm
  | false => exact h

/-- Constructive evaluation of captured-variable arguments `vE nm` from `LocalsBound`. -/
private theorem evalCapArgs_of_localsBound {world : World F} {locals : Environment F Nat} {h : Heap F} :
    ∀ (nms : List String),
      (∀ nm ∈ nms, LocalsBound locals nm) →
      ∃ capWs, EvalCapArgs locals nms capWs ∧
        EvalArgsN world 0 [] locals (nms.map fun nm => qualifyExprF F (vE nm)) h capWs h
  | [], _ => ⟨[], trivial, .nil⟩
  | nm :: rest, hcov => by
    obtain ⟨w, hfind⟩ := hcov nm List.mem_cons_self
    obtain ⟨ws, hcap, hev⟩ := evalCapArgs_of_localsBound rest (fun s hs => hcov s (List.mem_cons_of_mem _ hs))
    refine ⟨w :: ws, ⟨hfind, hcap⟩, .cons ?_ hev⟩
    simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using
      (EvalExprN.var (world := world) (d := 0) (types := []) hfind)

omit [Field F] [DecidableEq F] in
private theorem evalCapArgs_of_capAgree_fwd {localsDef localsCur : Environment F Nat} :
    ∀ {nms : List String} {capWs : List (SourceValue F)},
      CapAgree nms localsDef localsCur →
      EvalCapArgs localsCur nms capWs →
      EvalCapArgs localsDef nms capWs
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | nm :: _, w :: _, hag, ⟨hfind, htl⟩ =>
    ⟨hag nm List.mem_cons_self w hfind,
     evalCapArgs_of_capAgree_fwd (fun s hs => hag s (List.mem_cons_of_mem _ hs)) htl⟩

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_jp_caps {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {j : JoinId} {ps : List Var} {isRec : Bool} {body k : Code}
    {capVars : List (String × Rep)}
    (hcapSub : ∀ p ∈ capVars, p ∈ (vm.map fun q => q.2) ++ jenv.flatMap TJEntry.capVars)
    (hcapTrue : fc = true → ∀ nm ∈ capVars.map Prod.fst,
      nm ∈ freeCodeNames' vm ps (if isRec then (j, []) :: jenvMapOf jenv else jenvMapOf jenv) body)
    (h : ScopeCovered fc vm jenv locals (.jp j ps isRec body k)) :
    ∀ nm ∈ capVars.map Prod.fst, LocalsBound locals nm := by
  unfold ScopeCovered at h
  cases fc with
  | true =>
    intro nm hnm
    have hbf := hcapTrue rfl nm hnm
    apply h nm
    simp only [freeCodeNames', freeCodeNamesAcc']
    rw [mem_freeCodeNamesAcc'_iff, mem_addUniqueStrs']
    exact Or.inl (Or.inr (by simpa [freeCodeNames', List.append_nil] using hbf))
  | false =>
    intro nm hnm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnm
    rcases List.mem_append.mp (hcapSub p hp) with h1 | h2
    · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp h1
      exact h.1 p.1 (List.mem_map.mpr ⟨q, hq, congrArg Prod.fst hqEq⟩)
    · obtain ⟨je, hje, hpe⟩ := List.mem_flatMap.mp h2
      exact h.2 p.1 (List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨p, hpe, rfl⟩⟩)

omit [Field F] [DecidableEq F] in
private theorem localsBound_of_mem_map_fst {locals : Environment F Nat} {nm : String}
    (hmem : nm ∈ locals.map Prod.fst) : LocalsBound locals nm := by
  obtain ⟨p, hp, hpEq⟩ := List.mem_map.mp hmem
  cases hf : locals.find? (·.1 == nm) with
  | some q =>
    have hqB : (q.1 == nm) = true := List.find?_some (p := fun x : String × SourceValue F => x.1 == nm) hf
    have hqEq : q.1 = nm := beq_iff_eq.mp hqB
    exact ⟨q.2, hqEq ▸ hf⟩
  | none =>
    exfalso
    have hne := List.find?_eq_none.mp hf p hp
    simp [hpEq] at hne

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_jp_body {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {j : JoinId} {ps : List Var} {isRec : Bool} {body : Code}
    {pns : List String} {paramReps : List Rep} {ji : TJEntry}
    {capWs ws : List (SourceValue F)}
    (hjiId : ji.id = j)
    (hcapLen : (ji.capVars.map Prod.fst).length = capWs.length)
    (hpLen : ps.length = pns.length)
    (hrLen : pns.length = paramReps.length)
    (hwLen : pns.length = ws.length)
    (hcapFalse : fc = false →
      ∀ nm ∈ (vm.map fun q => q.2.1) ++ jenv.flatMap (fun je => je.capVars.map Prod.fst),
        nm ∈ ji.capVars.map Prod.fst)
    (hcapTrue : fc = true →
      ∀ nm ∈ freeCodeNames' vm ps (if isRec then (j, []) :: jenvMapOf jenv else jenvMapOf jenv) body,
        nm ∈ ji.capVars.map Prod.fst) :
    ScopeCovered fc (bindTVm vm ps (pns.zip paramReps)) (if isRec then ji :: jenv else jenv)
      ((ji.capVars.map Prod.fst).zip capWs ++ pns.zip ws) body := by
  have hBoundInCap : ∀ nm ∈ ji.capVars.map Prod.fst,
      LocalsBound ((ji.capVars.map Prod.fst).zip capWs ++ pns.zip ws) nm := by
    intro nm hnm
    apply localsBound_of_mem_map_fst
    rw [List.map_append, List.map_fst_zip (by omega)]
    exact List.mem_append_left _ hnm
  have hBoundInPns : ∀ nm ∈ pns,
      LocalsBound ((ji.capVars.map Prod.fst).zip capWs ++ pns.zip ws) nm := by
    intro nm hnm
    apply localsBound_of_mem_map_fst
    rw [List.map_append, List.map_fst_zip (by omega), List.map_fst_zip (by omega)]
    exact List.mem_append_right _ hnm
  unfold ScopeCovered
  cases fc with
  | true =>
    intro nm hnm
    have hsub := freeCodeNames'_sub body
      (vm1 := bindTVm vm ps (pns.zip paramReps)) (vm2 := vm)
      (bound1 := []) (bound2 := ps)
      (jmap1 := jenvMapOf (if isRec then ji :: jenv else jenv))
      (jmap2 := if isRec then (j, []) :: jenvMapOf jenv else jenvMapOf jenv)
      (extra := fun s => s ∈ pns ∨ s ∈ ji.capVars.map Prod.fst)
      (fun y ny ry _ hl => by
        rcases lookup_bindTVm_inv hpLen hrLen hl with ⟨_, hny⟩ | ⟨hni, hl'⟩
        · exact Or.inl (Or.inl hny)
        · exact Or.inr ⟨hni, ry, hl'⟩)
      (fun j0 s0 hs0 => by
        cases hrec : isRec with
        | false =>
          simp only [hrec, Bool.false_eq_true, ↓reduceIte] at hs0 ⊢
          exact Or.inr hs0
        | true =>
          simp only [hrec, ↓reduceIte, jenvMapOf, List.map_cons, hjiId] at hs0 ⊢
          by_cases hjEq : j0 = j
          · subst hjEq
            simp only [List.lookup, beq_self_eq_true, Option.getD_some] at hs0
            exact Or.inl (Or.inr hs0)
          · simp only [List.lookup, beq_false_of_ne hjEq] at hs0 ⊢
            exact Or.inr hs0)
      nm hnm
    rcases hsub with (hpn | hcap) | hbf
    · exact hBoundInPns nm hpn
    · exact hBoundInCap nm hcap
    · exact hBoundInCap nm (hcapTrue rfl nm hbf)
  | false =>
    constructor
    · intro nm hnm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnm
      rcases bindTVm_mem_fwd hp with hvm | ⟨_, _, nr, hnr, rfl⟩
      · exact hBoundInCap p.2.1
          (hcapFalse rfl p.2.1 (List.mem_append_left _ (List.mem_map.mpr ⟨p, hvm, rfl⟩)))
      · exact hBoundInPns nr.1 (List.of_mem_zip hnr).1
    · intro nm hnm
      cases hrec : isRec with
      | false =>
        simp only [hrec, Bool.false_eq_true, ↓reduceIte] at hnm
        exact hBoundInCap nm (hcapFalse rfl nm (List.mem_append_right _ hnm))
      | true =>
        simp only [hrec, ↓reduceIte, List.flatMap_cons, List.mem_append] at hnm
        rcases hnm with hcap | hrest
        · exact hBoundInCap nm hcap
        · exact hBoundInCap nm (hcapFalse rfl nm (List.mem_append_right _ hrest))

omit [Field F] [DecidableEq F] in
private theorem scopeCovered_jp_cont {fc : Bool} {vm : TVarMap} {jenv : List TJEntry}
    {locals : Environment F Nat} {j : JoinId} {ps : List Var} {isRec : Bool} {body k : Code}
    {ji : TJEntry}
    (hjiId : ji.id = j)
    (hcapSub : ∀ p ∈ ji.capVars, p ∈ (vm.map fun q => q.2) ++ jenv.flatMap TJEntry.capVars)
    (hcapTrue : fc = true → ∀ nm ∈ ji.capVars.map Prod.fst,
      nm ∈ freeCodeNames' vm ps (if isRec then (j, []) :: jenvMapOf jenv else jenvMapOf jenv) body)
    (h : ScopeCovered fc vm jenv locals (.jp j ps isRec body k)) :
    ScopeCovered fc vm (ji :: jenv) locals k := by
  unfold ScopeCovered at h ⊢
  cases fc with
  | true =>
    intro nm hnm
    set bf := freeCodeNames' vm ps (if isRec then (j, []) :: jenvMapOf jenv else jenvMapOf jenv) body
    have hsub := freeCodeNames'_sub k (vm1 := vm) (vm2 := vm)
      (bound1 := []) (bound2 := [])
      (jmap1 := jenvMapOf (ji :: jenv)) (jmap2 := (j, bf) :: jenvMapOf jenv)
      (extra := fun _ => False)
      (fun _ _ ry _ hl => Or.inr ⟨by simp, ry, hl⟩)
      (fun j0 s0 hs0 => by
        simp only [jenvMapOf, List.map_cons, hjiId] at hs0
        by_cases hjEq : j0 = j
        · subst hjEq
          simp only [List.lookup, beq_self_eq_true, Option.getD_some] at hs0 ⊢
          exact Or.inr (hcapTrue rfl s0 hs0)
        · simp only [List.lookup, beq_false_of_ne hjEq] at hs0 ⊢
          exact Or.inr hs0)
      nm hnm
    rcases hsub with hf | hk
    · exact False.elim hf
    · apply h nm
      simp only [freeCodeNames', freeCodeNamesAcc']
      rw [mem_freeCodeNamesAcc'_iff]
      exact Or.inr (by simpa [bf, freeCodeNames', List.append_nil] using hk)
  | false =>
    refine ⟨h.1, fun nm hnm => ?_⟩
    simp only [List.flatMap_cons, List.mem_append] at hnm
    rcases hnm with hcap | hrest
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcap
      rcases List.mem_append.mp (hcapSub p hp) with h1 | h2
      · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp h1
        exact h.1 p.1 (List.mem_map.mpr ⟨q, hq, congrArg Prod.fst hqEq⟩)
      · obtain ⟨je, hje, hpe⟩ := List.mem_flatMap.mp h2
        exact h.2 p.1 (List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨p, hpe, rfl⟩⟩)
    · exact h.2 nm hrest

end EnvAndScope

/-! ### Section 3B.4 — `TypedForwardWorld` Function/Entry Accessors & Depth-Bounded `ptrEq` Wrapper Forward Simulation -/

section WorldAccessors

variable {F : Type} [Field F] [DecidableEq F]

private theorem mapM_tFunE_demandLe {cx : TCx} {wraps : List PtrEqWrapSpec} :
    ∀ {xs : List (FunId × Fun)} {st0 st1 : TState} {ys : List (List Lower.Fn)},
      xs.mapM (m := TLowerM) (fun (f, fd) => tFunE cx f fd (wraps.find? (·.fid == f))) st0 = .ok (ys, st1) →
      DemandLe st0.demand st1.demand
  | [], _, _, _, h => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact DemandLe.refl _
  | (f, fd) :: tl, _, _, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, s1, h1, h⟩ := tBind_ok_inv h
    obtain ⟨_, s2, h2, h⟩ := tBind_ok_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact (tFunE_spec h1).1.demand.trans (mapM_tFunE_demandLe h2)

private theorem mapM_tEntryE_demandLe_fwd {cx : TCx} :
    ∀ {xs : List (Nat × FunId)} {st0 st1 : TState} {ys : List (Lower.Fn × Rep)},
      xs.mapM (m := TLowerM) (fun (i, f) => tEntryE cx i f) st0 = .ok (ys, st1) →
      DemandLe st0.demand st1.demand
  | [], _, _, _, h => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact DemandLe.refl _
  | (_, _) :: tl, _, _, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, s1, h1, h⟩ := tBind_ok_inv h
    obtain ⟨_, s2, h2, h⟩ := tBind_ok_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact (tEntryE_spec h1).1.demand.trans (mapM_tEntryE_demandLe_fwd h2)

private theorem mapM_tFunE_mem_inv {cx : TCx} {wraps : List PtrEqWrapSpec} :
    ∀ {xs : List (FunId × Fun)} {st0 st1 : TState} {ys : List (List Lower.Fn)} {f : FunId} {fd : Fun},
      xs.mapM (m := TLowerM) (fun (f, fd) => tFunE cx f fd (wraps.find? (·.fid == f))) st0 = .ok (ys, st1) →
      (f, fd) ∈ xs →
      ∃ stA stB fns,
        tFunE cx f fd (wraps.find? (·.fid == f)) stA = .ok (fns, stB) ∧
        DemandLe stB.demand st1.demand ∧
        fns ∈ ys
  | [], _, _, _, _, _, _, hm => by cases hm
  | (f0, fd0) :: tl, st0, st1, ys, f, fd, h, hm => by
    rw [List.mapM_cons] at h
    obtain ⟨fns0, s1, h1, h⟩ := tBind_ok_inv h
    obtain ⟨ysTail, s2, h2, h⟩ := tBind_ok_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases List.mem_cons.mp hm with hEq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨st0, s1, fns0, h1, mapM_tFunE_demandLe h2, List.mem_cons_self⟩
    · obtain ⟨stA, stB, fns, htf, hdem, hmem⟩ := mapM_tFunE_mem_inv h2 htl
      exact ⟨stA, stB, fns, htf, hdem, List.mem_cons_of_mem _ hmem⟩

private theorem mapM_tEntryE_getElem?_inv {cx : TCx} :
    ∀ {xs : List (Nat × FunId)} {st0 st1 : TState} {ys : List (Lower.Fn × Rep)}
      {idx : Nat} {pair : Nat × FunId},
      xs.mapM (m := TLowerM) (fun (i, f) => tEntryE cx i f) st0 = .ok (ys, st1) →
      xs[idx]? = some pair →
      ∃ stA stB ef retR,
        tEntryE cx pair.1 pair.2 stA = .ok ((ef, retR), stB) ∧
        DemandLe stB.demand st1.demand ∧
        ys[idx]? = some (ef, retR)
  | [], _, _, _, _, _, _, hget => by simp at hget
  | hd :: tl, st0, st1, ys, idx, pair, h, hget => by
    rw [List.mapM_cons] at h
    obtain ⟨y0, s1, h1, h⟩ := tBind_ok_inv h
    obtain ⟨ytl, s2, h2, h⟩ := tBind_ok_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      rcases y0 with ⟨ef, retR⟩
      exact ⟨st0, s1, ef, retR, h1, mapM_tEntryE_demandLe_fwd h2, rfl⟩
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget ⊢
      exact mapM_tEntryE_getElem?_inv h2 hget

private theorem providesFn_of_rewriteFn_mem {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    {g : Lower.Fn} (hmem : Peephole.rewriteFn g ∈ lp.program.functions) :
    WorldProvidesFnWellFormed enums world (qualified g.name)
      (g.params.map fun (nm, ty) => (nm, tyToCore ty))
      (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
  fw.providesFn (Peephole.rewriteFn g) hmem

private theorem getElem?_zip_range {α : Type*} :
    ∀ (xs : List α) (i : Nat) (x : α), xs[i]? = some x → ((List.range xs.length).zip xs)[i]? = some (i, x) := by
  intro xs i x hx
  have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hlen : ((List.range xs.length).zip xs).length = xs.length := by simp
  rw [List.getElem?_eq_getElem (by omega), List.getElem_zip, List.getElem_range]
  have hget : xs[i] = x := by
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hx; exact hx
  rw [hget]

/-- Extract full typed lowering metadata and `WorldProvidesFnWellFormed` guarantees for any
user function `f` in `P` from `TypedForwardWorld`. -/
theorem TypedForwardWorld.hasFun_fwd {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hcore : coreProgram P cert = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    let feat := scanFeatures P
    let cx : TCx := { P, cert, feat, sched }
    let fsh := cert.fn f
    let ps := fd.params.map Prod.fst
    let paramReps := ps.map fun p => repOf P cert feat (fsh.var p)
    let retR := repOf P cert feat fsh.ret
    ∃ (baseIdx : Nat) (stIn stOut : TState) (body : Lower.Expr),
      let pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
      let paramTys := (pns.zip paramReps).map fun (nm, r) => (nm, repCoreTy P cert feat r)
      let initOffs : OffMap :=
        (ps.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
          match r with | .nat _ => some (p, (nm, 0)) | _ => none
      stIn.nextLocal = baseIdx + fd.params.length ∧
      stIn.lifted = [] ∧
      tCodeE cx f fsh retR (bindTVm [] ps (pns.zip paramReps)) [] [] initOffs [] fd.body stIn =
        .ok (body, stOut) ∧
      DemandLe stOut.demand lp.demand ∧
      (∀ p ∈ ps, repOf P cert feat (fsh.var p) = .obj → lp.demand.needObj = true) ∧
      isCleanNoU32 body = true ∧
      (WorldProvidesFnWellFormed enums world (qualified (funName f)) paramTys
          (qualifyExprF F (Peephole.rewriteExpr body)) ∨
        ∃ w p0 p1,
          pns.length = w.prefixLen + 2 ∧
          pns.drop w.prefixLen = [p0, p1] ∧
          w ∈ (discoverPtrEqPlan P cert feat sched).wraps ∧
          w.fid = f ∧
          WorldProvidesFnWellFormed enums world (qualified (funName f)) paramTys
            (qualifyExprF F (Peephole.rewriteExpr (ptrEqWrapperBody w pns p0 p1))) ∧
          WorldProvidesFnWellFormed enums world (qualified (slowFunName f)) paramTys
            (qualifyExprF F (Peephole.rewriteExpr body))) ∧
      (∀ g ∈ stOut.lifted,
        isCleanNoU32 g.body = true ∧
        WorldProvidesFnWellFormed enums world (qualified g.name)
          (g.params.map fun (nm, ty) => (nm, tyToCore ty))
          (qualifyExprF F (Peephole.rewriteExpr g.body))) := by
  obtain ⟨_, _, stDatas, stFuns, stFinal, fnGroups, entries, _, hmapFuns, hmapEnts,
          hdemEq, _, _, _, hfuncsEq⟩ := typedLowerProgram_inv fw.lowered
  have hmemList : (f, fd) ∈ P.funList := funList_mem_of_fun? hfun hsz
  obtain ⟨stA, stB, fns, htf, hdemB, hfnsMem⟩ := mapM_tFunE_mem_inv hmapFuns hmemList
  have hdemEnts : DemandLe stFuns.demand stFinal.demand := mapM_tEntryE_demandLe_fwd hmapEnts
  have hdemBLp : DemandLe stB.demand lp.demand := by
    rw [hdemEq]; exact hdemB.trans hdemEnts
  obtain ⟨_, stIn, stOut, body, hnl, hlifIn, _, hcode, hdemOutB, hfnsEq, hclean⟩ := tFunE_spec htf
  obtain ⟨hbodyClean, hliftedClean⟩ := hclean hcore rfl hfun hsz
  have hfnMemLp : ∀ g ∈ fns, Peephole.rewriteFn g ∈ lp.program.functions := by
    intro g hg
    rw [hfuncsEq]
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨g, List.mem_flatten.mpr ⟨fns, hfnsMem, hg⟩, rfl⟩
  set feat := scanFeatures P
  set cx : TCx := { P, cert, feat, sched }
  set fsh := cert.fn f
  set ps := fd.params.map Prod.fst
  set paramReps := ps.map fun p => repOf P cert feat (fsh.var p)
  set pns := (List.range fd.params.length).map (fun k => localName (stA.nextLocal + k))
  set wraps := (discoverPtrEqPlan P cert feat sched).wraps
  have hParamTysEq :
      (((pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)).map fun (nm, ty) => (nm, tyToCore ty)) =
      (pns.zip paramReps).map fun (nm, r) => (nm, repCoreTy P cert feat r) := by
    simp only [List.map_map]
    congr 1; funext ⟨nm, r⟩
    simp only [Function.comp_def, Prod.mk.injEq, true_and, TCx.aiurTy]
    exact tyToCore_aiurTyOf P cert feat r
  refine ⟨stA.nextLocal, stIn, stOut, body, hnl, hlifIn, hcode, hdemOutB.trans hdemBLp,
    fun p hp hobj => hdemBLp.needObj (tFunE_paramNeedObj htf hp hobj), hbodyClean, ?_, ?_⟩
  · rcases tFunBuildFns_mem_main_or_wrap cx f fd (wraps.find? (·.fid == f))
        pns paramReps (repOf P cert feat fsh.ret) body stOut.lifted with
        hMain | ⟨w, p0, p1, hfind, hlen, hdrop, hWrapMem, hSlowMem⟩
    · left
      have hprov := providesFn_of_rewriteFn_mem fw (hfnMemLp _ (by rw [hfnsEq]; exact hMain))
      dsimp only at hprov
      rw [hParamTysEq] at hprov
      exact hprov
    · right
      have hwMem : w ∈ wraps := List.mem_of_find?_eq_some hfind
      have hwFid : w.fid = f := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      have hprovW := providesFn_of_rewriteFn_mem fw (hfnMemLp _ (by rw [hfnsEq]; exact hWrapMem))
      have hprovS := providesFn_of_rewriteFn_mem fw (hfnMemLp _ (by rw [hfnsEq]; exact hSlowMem))
      dsimp only at hprovW hprovS
      rw [hParamTysEq] at hprovW hprovS
      exact ⟨w, p0, p1, hlen, hdrop, hwMem, hwFid, hprovW, hprovS⟩
  · intro g hg
    exact ⟨hliftedClean g hg,
      providesFn_of_rewriteFn_mem fw
        (hfnMemLp g (by rw [hfnsEq]; exact tFunBuildFns_mem_lifted _ _ _ _ _ _ _ _ _ hg))⟩

/-- Extract full typed lowering metadata and `WorldProvidesFnWellFormed` for an exported entry
wrapper `Prog::main<i>` from `TypedForwardWorld`. -/
theorem TypedForwardWorld.hasEntry_fwd {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f) :
    let feat := scanFeatures P
    let cx : TCx := { P, cert, feat, sched }
    ∃ fd st1 st2 argEs,
      P.fun? f = some fd ∧
      f < P.size ∧
      lp.exportReps[i]? = some (repOf P cert feat (cert.fn f).ret) ∧
      (fd.params.length > 0 → lp.demand.needCheckU56 = true) ∧
      ((List.range fd.params.length).zip
        ((fd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn f).var p))).mapM
          (m := TLowerM) (fun (j, pr) =>
            let pName := entryParamName j
            coerceE cx (.nat natLimit) pr (seqE (callE "check_u56" [vE pName]) (vE pName))) st1 =
        .ok (argEs, st2) ∧
      DemandLe st2.demand lp.demand ∧
      WorldProvidesFnWellFormed enums world (qualified (entryName i))
        ((List.range fd.params.length).map fun j => (entryParamName j, Aiur.Ty.field))
        (qualifyExprF F (callE (funName f) argEs)) := by
  obtain ⟨_, _, _, stFuns, stFinal, _, entries, _, _, hmapEnts,
          hdemEq, _, hexpRepsEq, _, hfuncsEq⟩ := typedLowerProgram_inv fw.lowered
  have hzipGet : ((List.range P.exports.length).zip P.exports)[i]? = some (i, f) :=
    getElem?_zip_range P.exports i f hexp
  obtain ⟨stA, stB, ef, retR, hte, hdemB, hentGet⟩ := mapM_tEntryE_getElem?_inv hmapEnts hzipGet
  obtain ⟨_, fd, st1, argEs, hfun, hsz, hretEq, _, hchk56, hmap, hefEq⟩ := tEntryE_spec hte
  have hdemBLp : DemandLe stB.demand lp.demand := hdemEq ▸ hdemB
  have hdem1B : DemandLe st1.demand stB.demand := by
    have hgo : ∀ (ls : List (Nat × Rep)) s0 s1 rs,
        ls.mapM (m := TLowerM) (fun (j, pr) =>
          coerceE { P, cert, feat := scanFeatures P, sched } (.nat natLimit) pr
            (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) s0 = .ok (rs, s1) →
        DemandLe s0.demand s1.demand := by
      intro ls; induction ls with
      | nil =>
        intro s0 s1 rs hm
        simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨_, rfl⟩ := hm; exact DemandLe.refl _
      | cons hd tl ih =>
        intro s0 s1 rs hm
        rw [List.mapM_cons] at hm
        obtain ⟨_, sa, h1, hm⟩ := tBind_ok_inv hm
        obtain ⟨_, sb, h2, hm⟩ := tBind_ok_inv hm
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨_, rfl⟩ := hm
        exact (coerceE_spec h1).1.demand.trans (ih sa sb _ h2)
    exact hgo _ st1 stB argEs hmap
  have hefMem : ef ∈ lp.program.functions := by
    rw [hfuncsEq]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(ef, retR), List.mem_of_getElem? hentGet, rfl⟩
  have hprov := fw.providesFn ef hefMem
  have hparamsCore : (ef.params.map fun (nm, ty) => (nm, tyToCore ty)) =
      (List.range fd.params.length).map fun j => (entryParamName j, Aiur.Ty.field) := by
    rw [hefEq]; simp only [List.map_map]; congr 1; funext j; simp [tyToCore]
  refine ⟨fd, st1, stB, argEs, hfun, hsz, ?_, fun hpos => (hdem1B.trans hdemBLp).needCheckU56 (hchk56 hpos),
    hmap, hdemBLp, ?_⟩
  · rw [hexpRepsEq, List.getElem?_map, hentGet]; simp [hretEq]; rfl
  · rw [hparamsCore] at hprov
    rw [hefEq] at hprov
    exact hprov

private theorem evalArgsN_map_var_fwd {world : World F} {d : Nat} {locals : Environment F Nat}
    {h : Heap F} :
    ∀ {ks : List String} {ws : List (SourceValue F)},
      ks.length = ws.length →
      (∀ p ∈ ks.zip ws, locals.find? (·.1 == p.1) = some p) →
      EvalArgsN world d [] locals (ks.map Aiur.Generic.Expr.var) h ws h
  | [], [], _, _ => .nil
  | _ :: _, [], hlen, _ => by cases hlen
  | [], _ :: _, hlen, _ => by cases hlen
  | k :: ks, w :: ws, hlen, hloc =>
    .cons (.var (hloc (k, w) (by simp)))
      (evalArgsN_map_var_fwd (Nat.succ.inj hlen) (fun p hp => hloc p (by simp [hp])))

/-- Depth-bounded (`EvalFnN`) forward simulation of a `ptrEq`-wrapped function `Prog::f<fid>`. -/
theorem evalFnN_ptrEqWrapper_fwd
    (fc : FieldCompatible F) {P : Program} {cert : ShapeCert} {feat : Features}
    {world : World F}
    {cands : List PtrEqCand} {w : PtrEqWrapSpec} {pfxNames : List String} {p0 p1 : String}
    {pfxVs : List Fir.Val} {v1 v2 v : Fir.Val} {k : Nat}
    {pfxWs : List (SourceValue F)} {w1 w2 : SourceValue F} {h : Heap F}
    (hchk : Checked P cert) (hnd : (objCtorNames P).Nodup)
    (hrefl : checkReflEqProgram P cert cands = true)
    (hwrap : checkWrapSpec P cert feat cands w = true)
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxVLen : pfxVs.length = w.prefixLen)
    (hpfxWLen : pfxNames.length = pfxWs.length)
    (htvr1 : TVR P cert feat h (.data w.dataId) v1 w1)
    (htvr2 : TVR P cert feat h (.data w.dataId) v2 w2)
    (hvsOk : ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVs ++ [v1, v2]))
    (hcall : Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v)
    (hprep : world.prepare (qualified (funName w.fid)) (pfxWs ++ [w1, w2]) =
      .ok ([], (pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]),
        qualifyExprF F (Peephole.rewriteExpr (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1))))
    (hSlow : w1 ≠ w2 → ∃ dS r h', Heap.Extends h h' ∧
      EvalFnN world dS (qualified (slowFunName w.fid)) (pfxWs ++ [w1, w2]) h r h' ∧
      TVR P cert feat h' (.enum w.retEnumId) v r) :
    ∃ d r h', Heap.Extends h h' ∧
      EvalFnN world d (qualified (funName w.fid)) (pfxWs ++ [w1, w2]) h r h' ∧
      TVR P cert feat h' (.enum w.retEnumId) v r := by
  rw [rewriteExpr_ptrEqWrapperBody] at hprep
  have hwrap' := hwrap
  unfold checkWrapSpec at hwrap'
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hwrap'
  obtain ⟨⟨⟨⟨⟨cand, hcandMem, ⟨hcandFid, hcandTc⟩, hcandPfx⟩, hdip⟩, _⟩, henumCheck⟩, hctorCheck⟩ := hwrap'
  obtain ⟨a1, ha1Lt, rfl⟩ : ∃ a1, a1 < h.length ∧ w1 = .ptr (.enum (dataQName w.dataId)) a1 := by
    cases htvr1 with
    | dataVal hnp => rw [hdip] at hnp; cases hnp
    | dataPtrVal _ hat => exact ⟨_, (List.getElem?_eq_some_iff.mp hat).1, rfl⟩
  obtain ⟨a2, ha2Lt, rfl⟩ : ∃ a2, a2 < h.length ∧ w2 = .ptr (.enum (dataQName w.dataId)) a2 := by
    cases htvr2 with
    | dataVal hnp => rw [hdip] at hnp; cases hnp
    | dataPtrVal _ hat => exact ⟨_, (List.getElem?_eq_some_iff.mp hat).1, rfl⟩
  have hzipEq : (pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]) =
      pfxNames.zip pfxWs ++
        [(p0, Value.ptr (.enum (dataQName w.dataId)) a1), (p1, Value.ptr (.enum (dataQName w.dataId)) a2)] := by
    rw [List.zip_append hpfxWLen]; rfl
  have hfind0 : ((pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2])).find?
      (·.1 == p0) = some (p0, Value.ptr (.enum (dataQName w.dataId)) a1) :=
    find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  have hfind1 : ((pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2])).find?
      (·.1 == p1) = some (p1, Value.ptr (.enum (dataQName w.dataId)) a2) :=
    find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  have hbodyEq : qualifyExprF F (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1) =
      .matchValue (.builtin .ptrEq [.var p0, .var p1])
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] := by
    simp only [ptrEqWrapperBody, matchE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      qualifyName_enumName, qualifyName_slowFunName, Option.map_some, List.map_cons, List.map_nil,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, map_qualifyExprF_vE]
  rw [hbodyEq] at hprep
  by_cases ha : a1 = a2
  · subst ha
    have evPtr : EvalExprN world 0 [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
        (.builtin .ptrEq [.var p0, .var p1]) h (.field (1 : F)) h :=
      .builtin (.cons (.var hfind0) (.cons (.var hfind1) .nil))
        ⟨rfl, ha1Lt, ha1Lt, true, rfl, fun _ => .refl _⟩
    have hsel : SourceSemantics.selectArm world [] h (.field (1 : F))
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] =
        .ok (some ([], .construct (enumQName w.retEnumId) (some []) w.trueNm [])) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    have evArm1 : EvalExprN world 0 [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
        (.construct (enumQName w.retEnumId) (some []) w.trueNm []) h
        (.construct (enumQName w.retEnumId) w.trueNm []) h := by
      simpa [instanceName, Instance.symbol] using
        (EvalExprN.construct (world := world) (d := 0) (types := [])
          (locals := (pfxNames ++ [p0, p1]).zip
            (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
          (name := enumQName w.retEnumId) (typeArgs := some []) (ctor := w.trueNm) (before := h) .nil)
    have hkeq : FirValKeyEq v1 v2 := TVR_heapValueEq_inj fc hnd hchk.wf htvr1 htvr2 (.refl _)
    have hvsOk' : ValsOk cert Fir.Shape.arrEnc (cert.fn cand.fid).params (pfxVs ++ [v1, v2]) :=
      hcandFid.symm ▸ hvsOk
    obtain ⟨k', ci, hcallRefl, hciKey⟩ :=
      evalCall_refl_of_checkReflEq hchk hrefl hcandMem (hpfxVLen.trans hcandPfx.symm) hvsOk' hkeq
    have hcallRefl' : Fir.evalCall P k' w.fid (pfxVs ++ [v1, v2]) = .ok (.ctor ci []) :=
      hcandFid ▸ hcallRefl
    have hvEq : v = .ctor ci [] := by
      have heq := (IxCC.Fir.evalCall_mono P w.fid (pfxVs ++ [v1, v2])).eq_of_ne_timeout
        (k := k) (k' := k')
        (by rw [hcall]; intro hto; cases hto)
        (by rw [hcallRefl']; intro hto; cases hto)
      rw [hcall, hcallRefl', Sem.Result.ok.injEq] at heq
      exact heq
    have hciTc : ci.key = w.trueCtor := hciKey.trans hcandTc
    cases henum : cert.enum? w.retEnumId with
    | none => simp [henum] at henumCheck
    | some ks =>
      simp only [henum, List.contains_iff_mem] at henumCheck
      cases hatIdx : P.ctors[w.trueIdx]? with
      | none => simp [hatIdx] at hctorCheck
      | some entry =>
        simp only [hatIdx, Bool.and_eq_true, beq_iff_eq] at hctorCheck
        obtain ⟨⟨hentryKey, hentryAr⟩, hnmEq⟩ := hctorCheck
        refine ⟨0, .construct (enumQName w.retEnumId) w.trueNm [], h, Heap.Extends.refl h,
          .intro hprep (.matchValue evPtr hsel evArm1), ?_⟩
        rw [hvEq, hnmEq, ← hciTc]
        exact .enumVal henum (hciTc.symm ▸ henumCheck) hatIdx (hentryKey.trans hciTc.symm) hentryAr
  · have hneW : (Value.ptr (.enum (dataQName w.dataId)) a1 : SourceValue F) ≠
        Value.ptr (.enum (dataQName w.dataId)) a2 := fun h => ha (Value.ptr.inj h).2
    obtain ⟨dS, r, h', hext, evSlow, htvrR⟩ := hSlow hneW
    have evPtr : EvalExprN world (dS + 1) [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        (.builtin .ptrEq [.var p0, .var p1]) h (.field (0 : F)) h :=
      .builtin (.cons (.var hfind0) (.cons (.var hfind1) .nil))
        ⟨rfl, ha1Lt, ha2Lt, false, rfl, fun h => by cases h⟩
    have hsel : SourceSemantics.selectArm world [] h (.field (0 : F))
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] =
        .ok (some ([], .call (qualified (slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var))) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    have hallLen : (pfxNames ++ [p0, p1]).length =
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]).length := by
      simp [hpfxWLen]
    have evArgs : EvalArgsN world (dS + 1) [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        ((pfxNames ++ [p0, p1]).map .var) h
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]) h :=
      evalArgsN_map_var_fwd hallLen (fun p hp => find?_zip_of_nodup hpnsNd hp)
    have evArm2 : EvalExprN world (dS + 1) [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        (.call (qualified (slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) h r h' :=
      .call (Nat.lt_succ_self dS) evArgs (by simpa [instanceName, Instance.symbol] using evSlow)
    exact ⟨dS + 1, r, h', hext, .intro hprep (.matchValue evPtr hsel evArm2), htvrR⟩

end WorldAccessors

/-! ### Section 3B.5 — Whole-Program Forward Induction (`eval_tCodeE_complete`, `typed_forward_sound_N`, `typed_forward_sound`, `typed_entry_forward_sound`) -/

section MainForwardProof

variable {F : Type} [Field F] [DecidableEq F]

/-! #### Small Monad-Inversion, `AllLocalLt`, and Join-Point Helpers -/

private theorem markRep_step_inv_fwd {fMR : Rep → TLowerM Unit} {r : Rep}
    {α : Type} {f : Unit → TLowerM α} {st st' : TState} {a : α}
    (h : (fMR r >>= f) st = .ok (a, st'))
    (hObj : ∀ s, fMR .obj s = .ok ((), { s with demand := { s.demand with needObj := true } }))
    (hW64 : ∀ s, fMR .w64 s = .ok ((), { s with demand := { s.demand with needU64Bitwise := true } }))
    (hOther : ∀ r s, r ≠ .obj → r ≠ .w64 → fMR r s = .ok ((), s)) :
    ∃ s1, TStateLe st s1 ∧ s1.nextLocal = st.nextLocal ∧ s1.nextJp = st.nextJp ∧
      (r = .obj → s1.demand.needObj = true) ∧
      f () s1 = .ok (a, st') := by
  by_cases ho : r = .obj
  · subst ho
    simp only [bind, StateT.bind, Except.bind, hObj] at h
    exact ⟨{ st with demand := { st.demand with needObj := true } },
      ⟨Nat.le_refl _, Nat.le_refl _, rfl,
       by constructor <;> first | exact id | (intro _; rfl)⟩,
      rfl, rfl, fun _ => rfl, h⟩
  · by_cases hw : r = .w64
    · subst hw
      simp only [bind, StateT.bind, Except.bind, hW64] at h
      exact ⟨{ st with demand := { st.demand with needU64Bitwise := true } },
        ⟨Nat.le_refl _, Nat.le_refl _, rfl,
         by constructor <;> first | exact id | (intro _; rfl)⟩,
        rfl, rfl, (fun hc => by cases hc), h⟩
    · simp only [bind, StateT.bind, Except.bind, hOther r st ho hw] at h
      exact ⟨st, TStateLe.refl st, rfl, rfl, fun hc => absurd hc ho, h⟩

private theorem forIn_markRep_step_inv_fwd {β α : Type} {g : β → Rep} {xs : List β}
    {fMR : Rep → TLowerM Unit} {f : PUnit → TLowerM α} {st st' : TState} {a : α}
    (h : ((forIn xs PUnit.unit (fun x _ => StateT.bind (fMR (g x)) fun _ =>
        StateT.pure (ForInStep.yield PUnit.unit)) : TLowerM PUnit) >>= f) st = .ok (a, st'))
    (hObj : ∀ s, fMR .obj s = .ok ((), { s with demand := { s.demand with needObj := true } }))
    (hW64 : ∀ s, fMR .w64 s = .ok ((), { s with demand := { s.demand with needU64Bitwise := true } }))
    (hOther : ∀ r s, r ≠ .obj → r ≠ .w64 → fMR r s = .ok ((), s)) :
    ∃ s1, TStateLe st s1 ∧ s1.nextLocal = st.nextLocal ∧ s1.nextJp = st.nextJp ∧
      (∀ x ∈ xs, g x = .obj → s1.demand.needObj = true) ∧
      f PUnit.unit s1 = .ok (a, st') := by
  have hloop : ∀ (ys : List β) (s0 : TState),
      ∃ s1, (forIn ys PUnit.unit (fun x _ => StateT.bind (fMR (g x)) fun _ =>
          StateT.pure (ForInStep.yield PUnit.unit)) : TLowerM PUnit) s0 = .ok (PUnit.unit, s1) ∧
        TStateLe s0 s1 ∧ s1.nextLocal = s0.nextLocal ∧ s1.nextJp = s0.nextJp ∧
        (∀ x ∈ ys, g x = .obj → s1.demand.needObj = true) := by
    intro ys
    induction ys with
    | nil =>
      intro s0
      exact ⟨s0, rfl, TStateLe.refl s0, rfl, rfl, fun _ hm => by cases hm⟩
    | cons y yt ih =>
      intro s0
      have hstep : ∃ sA, fMR (g y) s0 = .ok ((), sA) ∧ TStateLe s0 sA ∧
          sA.nextLocal = s0.nextLocal ∧ sA.nextJp = s0.nextJp ∧
          (g y = .obj → sA.demand.needObj = true) := by
        by_cases ho : g y = .obj
        · rw [ho, hObj]
          exact ⟨_, rfl, ⟨Nat.le_refl _, Nat.le_refl _, rfl,
            by constructor <;> first | exact id | (intro _; rfl)⟩, rfl, rfl, fun _ => rfl⟩
        · by_cases hw : g y = .w64
          · rw [hw, hW64]
            exact ⟨_, rfl, ⟨Nat.le_refl _, Nat.le_refl _, rfl,
              by constructor <;> first | exact id | (intro _; rfl)⟩, rfl, rfl, fun hc => by cases hc⟩
          · rw [hOther _ _ ho hw]
            exact ⟨s0, rfl, TStateLe.refl s0, rfl, rfl, fun hc => absurd hc ho⟩
      obtain ⟨sA, hmr, hleA, hnlA, hnjA, hobjA⟩ := hstep
      obtain ⟨sB, htl, hleB, hnlB, hnjB, hobjB⟩ := ih sA
      refine ⟨sB, ?_, hleA.trans hleB, hnlB.trans hnlA, hnjB.trans hnjA, fun x hx hgx => ?_⟩
      · simp only [List.forIn_cons, bind, StateT.bind, StateT.pure, Except.bind, pure, Except.pure, hmr]
        exact htl
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact hleB.demand.needObj (hobjA hgx)
        · exact hobjB x hmem hgx
  obtain ⟨s1, hfor, hle1, hnl1, hnj1, hobj1⟩ := hloop xs st
  simp only [bind, StateT.bind, Except.bind, hfor] at h
  exact ⟨s1, hle1, hnl1, hnj1, hobj1, h⟩

private theorem tFreshLocal_step_inv_fwd {m : TLowerM String}
    {α : Type} {f : String → TLowerM α} {st st' : TState} {a : α}
    (h : (m >>= f) st = .ok (a, st'))
    (heq : ∀ s, m s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) :
    TStateLe st { st with nextLocal := st.nextLocal + 1 } ∧
    f (localName st.nextLocal) { st with nextLocal := st.nextLocal + 1 } = .ok (a, st') := by
  simp only [bind, StateT.bind, Except.bind, heq] at h
  exact ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, h⟩

private theorem tFreshJp_step_inv_fwd {m : TLowerM Nat}
    {α : Type} {f : Nat → TLowerM α} {st st' : TState} {a : α}
    (h : (m >>= f) st = .ok (a, st'))
    (heq : ∀ s, m s = .ok (s.nextJp, { s with nextJp := s.nextJp + 1 })) :
    TStateLe st { st with nextJp := st.nextJp + 1 } ∧
    f st.nextJp { st with nextJp := st.nextJp + 1 } = .ok (a, st') := by
  simp only [bind, StateT.bind, Except.bind, heq] at h
  exact ⟨⟨Nat.le_refl _, Nat.le_succ _, rfl, DemandLe.refl _⟩, h⟩

private theorem tFreshLocals_step_inv_fwd {fFL : Nat → TLowerM (List String)} {n : Nat}
    {α : Type} {f : List String → TLowerM α} {st st' : TState} {a : α}
    (h : (fFL n >>= f) st = .ok (a, st'))
    (h0 : ∀ s, fFL 0 s = .ok ([], s))
    (hS : ∀ k s, fFL (k + 1) s =
      (fFL k { s with nextLocal := s.nextLocal + 1 }).bind fun (t, s') =>
        .ok (localName s.nextLocal :: t, s')) :
    TStateLe st { st with nextLocal := st.nextLocal + n } ∧
    f ((List.range n).map fun i => localName (st.nextLocal + i))
      { st with nextLocal := st.nextLocal + n } = .ok (a, st') := by
  have hfl : ∀ k s, fFL k s =
      .ok ((List.range k).map (fun i => localName (s.nextLocal + i)),
           { s with nextLocal := s.nextLocal + k }) := by
    intro k
    induction k with
    | zero => intro s; simpa using h0 s
    | succ k ih =>
      intro s
      rw [hS k s, ih { s with nextLocal := s.nextLocal + 1 }]
      simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq]
      constructor
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1; apply List.map_congr_left; intro i _
        simp only [Function.comp_def]; congr 1; omega
      · cases s; simp only [TState.mk.injEq, and_true]; omega
  simp only [bind, StateT.bind, Except.bind, hfl] at h
  exact ⟨⟨Nat.le_add_right _ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, h⟩

private theorem tEmitLifted_step_inv_fwd {fE : Lower.Fn → TLowerM Unit} {g : Lower.Fn}
    {α : Type} {f : Unit → TLowerM α} {st st' : TState} {a : α}
    (h : (fE g >>= f) st = .ok (a, st'))
    (heq : ∀ g s, fE g s = .ok ((), { s with lifted := s.lifted ++ [g] })) :
    TCodeStateLe st { st with lifted := st.lifted ++ [g] } ∧
    f () { st with lifted := st.lifted ++ [g] } = .ok (a, st') := by
  simp only [bind, StateT.bind, Except.bind, heq] at h
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _, fun _ hm => List.mem_append_left _ hm, DemandLe.refl _⟩, h⟩

private theorem bindTVm_poly_fwd (fBV : TVarMap → List Var → List (String × Rep) → TVarMap)
    (hCons : ∀ vm x xs nr nrs, fBV vm (x :: xs) (nr :: nrs) = fBV ((x, nr) :: vm) xs nrs)
    (hNilL : ∀ vm nrs, fBV vm [] nrs = vm)
    (hNilR : ∀ vm x xs, fBV vm (x :: xs) [] = vm) :
    ∀ vm ps nrs, fBV vm ps nrs = bindTVm vm ps nrs := by
  intro vm ps
  induction ps generalizing vm with
  | nil => intro nrs; exact hNilL vm nrs
  | cons x xs ih =>
    intro nrs
    cases nrs with
    | nil => exact hNilR vm x xs
    | cons nr nrs' => rw [hCons, ih, bindTVm]

private theorem paramsOk_eq_map_fwd {fsh : FunShapes} :
    ∀ {ps : List Var} {σs : List Shape}, ParamsOk fsh ps σs → σs = ps.map fsh.var
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons tl => congrArg _ (paramsOk_eq_map_fwd tl)

private theorem evalCall_valOk_fwd {P : Program} {cert : ShapeCert} (hchk : Checked P cert)
    {f : FunId} {k : Nat} {vs : List Fir.Val} {v : Fir.Val}
    (hsz : f < P.size) (hvs : ValsOk cert dummyEnc (cert.fn f).params vs)
    (hcall : Fir.evalCall P k f vs = .ok v) :
    ValOk cert dummyEnc (cert.fn f).ret v :=
  Fir.Proof.Shape.checkSound P cert hchk f k vs v hsz hvs (by rw [Fir.run_eq]; exact hcall)

private theorem namesBelow_of_allLocalLt {n : Nat} {nms : List String}
    (h : AllLocalLt n nms) : NamesBelow nms n := by
  intro nm hm k hk heq
  obtain ⟨j, hjLt, hjEq⟩ := h nm hm
  have := localName_inj (hjEq.symm.trans heq)
  omega

private theorem AllLocalLt_bindTVm_fwd {n m : Nat} {vm : TVarMap} {ps : List Var}
    {nrs : List (String × Rep)}
    (hvm : AllLocalLt n (vm.map fun p => p.2.1))
    (hnrs : AllLocalLt m (nrs.map Prod.fst))
    (hle : n ≤ m) :
    AllLocalLt m ((bindTVm vm ps nrs).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  rcases bindTVm_mem_fwd hp with h1 | ⟨_, _, nr, hnr, rfl⟩
  · exact hvm.mono hle p.2.1 (List.mem_map.mpr ⟨p, h1, rfl⟩)
  · exact hnrs nr.1 (List.mem_map.mpr ⟨nr, hnr, rfl⟩)

private theorem AllLocalLt_initOffs_fwd {m : Nat} {ps : List Var} {pns : List String} {rs : List Rep}
    (hpns : AllLocalLt m pns) :
    AllLocalLt m (((ps.zip (pns.zip rs)).filterMap fun (p, nm, r) =>
      match r with | .nat _ => some (p, (nm, 0)) | _ => none).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  obtain ⟨⟨p, nm, r⟩, hmem, hsome⟩ := List.mem_filterMap.mp hq
  cases r <;> simp only [Option.some.injEq, reduceCtorEq] at hsome
  subst hsome
  exact hpns nm (List.of_mem_zip (List.of_mem_zip hmem).2).1

private theorem AllLocalLt_loaded_filter_fwd {n m : Nat} {loaded : LoadedMap} {x : Var}
    (hld : AllLocalLt n (loaded.map fun p => p.2.1)) (hle : n ≤ m) :
    AllLocalLt m ((loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  exact hld.mono hle p.2.1 (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)

private theorem AllLocalLt_loaded_insert_fwd {n k m : Nat} {loaded : LoadedMap} {x : Var} {d : Nat}
    (hld : AllLocalLt n (loaded.map fun p => p.2.1)) (hk : k < m) (hle : n ≤ m) :
    AllLocalLt m (((x, (localName k, d)) :: loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs
  simp only [List.map_cons, List.mem_cons] at hs
  rcases hs with rfl | htl
  · exact ⟨k, hk, rfl⟩
  · exact AllLocalLt_loaded_filter_fwd hld hle s htl

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_offs_update_fwd {n m : Nat} {offs : OffMap} {locals : Environment F Nat}
    {x : Var} {xOff? : Option (String × Nat)}
    (hloc : AllLocalLt n (locals.map Prod.fst))
    (hoffs : AllLocalLt n (offs.map fun p => p.2.1))
    (hnew : ∀ baseNm d, xOff? = some (baseNm, d) → baseNm ∈ locals.map Prod.fst)
    (hle : n ≤ m) :
    AllLocalLt m ((match xOff? with
      | some off => (x, off) :: offs.filter (·.1 != x)
      | none => offs.filter (·.1 != x)).map fun (p : Var × String × Nat) => p.2.1) := by
  have hfilt : AllLocalLt m ((offs.filter (·.1 != x)).map fun p => p.2.1) := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact hoffs.mono hle p.2.1 (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)
  cases hx : xOff? with
  | none => exact hfilt
  | some off =>
    intro s hs
    simp only [List.map_cons, List.mem_cons] at hs
    rcases hs with rfl | htl
    · exact hloc.mono hle off.1 (hnew off.1 off.2 hx)
    · exact hfilt s htl

omit [Field F] [DecidableEq F] in
private theorem tAltsE_find_fwd {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep}
    {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {scrut : Var} {scrutR : Rep} :
    ∀ {alts : List Alt} {st st1 : TState} {altEs : List (CtorKey × Lower.Expr)} {k : CtorKey},
      tAltsE cx fid fsh retR vm jenv nz offs loaded scrut scrutR alts st = .ok (altEs, st1) →
      (∀ p, altEs.find? (·.1 == k) = some p →
        ∃ b stA stB,
          Alt.mk k b ∈ alts ∧
          b.size ≤ Code.altsSize alts ∧
          tCodeE cx fid fsh retR vm jenv
            (if scrutR.isFieldNat && cx.P.known.natSucc == some k then
              if nz.contains scrut then nz else scrut :: nz
             else nz)
            offs loaded b stA = .ok (p.2, stB) ∧
          st.nextLocal ≤ stA.nextLocal ∧
          (∀ g ∈ stB.lifted, g ∈ st1.lifted) ∧
          DemandLe stB.demand st1.demand ∧
          (AltsOk cx.P cx.cert fsh alts → CodeOk cx.P cx.cert fsh b) ∧
          (altsNarrowFree cx.P cx.cert fsh alts = true → codeNarrowFree cx.P cx.cert fsh b = true) ∧
          (altsParamsNodup alts = true → codeParamsNodup b = true) ∧
          (altsNoWordPrims alts = true → codeNoWordPrims b = true) ∧
          (altsNatCoreReps cx.P cx.cert cx.feat fsh alts = true →
            codeNatCoreReps cx.P cx.cert cx.feat fsh b = true) ∧
          (∀ kc ρ J d, Fir.evalAlts cx.P kc ρ J k alts d = Fir.eval cx.P kc ρ J b) ∧
          (∀ kc ρ J d, FirEvalAltsWithinLimit cx.P kc ρ J k alts d = FirEvalWithinLimit cx.P kc ρ J b)) ∧
      (altEs.find? (·.1 == k) = none →
        (∀ kc ρ J d, Fir.evalAlts cx.P kc ρ J k alts d =
          match d with | some dc => Fir.eval cx.P kc ρ J dc | none => .stuck) ∧
        (∀ kc ρ J d, FirEvalAltsWithinLimit cx.P kc ρ J k alts d =
          match d with | some dc => FirEvalWithinLimit cx.P kc ρ J dc | none => True))
  | [], st, st1, altEs, k, h => by
    simp only [tAltsE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ hp => by simp at hp,
      fun _ => ⟨fun kc ρ J d => Fir.evalAlts_nil cx.P kc ρ J k d,
                fun kc ρ J d => FirEvalAltsWithinLimit_nil cx.P kc ρ J k d⟩⟩
  | .mk k' b :: rest, st, st1, altEs, k, h => by
    unfold tAltsE at h
    obtain ⟨be, sMid, hb, h⟩ := tBind_ok_inv h
    obtain ⟨re, sEnd, hr, h⟩ := tBind_ok_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hle1 := (tCodeE_spec hb).1
    have hle2 := (tAltsE_spec hr).1
    obtain ⟨ihSome, ihNone⟩ := tAltsE_find_fwd (k := k) hr
    constructor
    · intro p hp
      simp only [List.find?_cons] at hp
      by_cases hk : k' = k
      · have hbeq : (k' == k) = true := beq_iff_eq.mpr hk
        simp only [hbeq, Option.some.injEq] at hp
        subst hp; subst hk
        refine ⟨b, st, sMid, List.mem_cons_self, by simp [Code.altsSize], hb, Nat.le_refl _,
          fun g hg => hle2.lifted g hg, hle2.demand,
          fun hok => by cases hok with | cons hbOk _ => exact hbOk,
          fun hnf => by simp only [altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.1,
          fun hpn => by simp only [altsParamsNodup, Bool.and_eq_true] at hpn; exact hpn.1,
          fun hnw => by simp only [altsNoWordPrims, Bool.and_eq_true] at hnw; exact hnw.1,
          fun hcr => by simp only [altsNatCoreReps, Bool.and_eq_true] at hcr; exact hcr.1,
          fun kc ρ J d => by rw [Fir.evalAlts_cons]; simp,
          fun kc ρ J d => by rw [FirEvalAltsWithinLimit_cons]; simp⟩
      · have hbeq : (k' == k) = false := beq_false_of_ne hk
        simp only [hbeq] at hp
        obtain ⟨b', stA, stB, hmem', hsz, hcode, hleA, hlifB, hdemB, hokB, hnfB, hpnB, hnwB, hcrB, hev, hlim⟩ :=
          ihSome p hp
        refine ⟨b', stA, stB, List.mem_cons_of_mem _ hmem', by simp only [Code.altsSize]; omega,
          hcode, Nat.le_trans hle1.nextLocal hleA, hlifB, hdemB,
          fun hok => hokB (by cases hok with | cons _ hrOk => exact hrOk),
          fun hnf => hnfB (by simp only [altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.2),
          fun hpn => hpnB (by simp only [altsParamsNodup, Bool.and_eq_true] at hpn; exact hpn.2),
          fun hnw => hnwB (by simp only [altsNoWordPrims, Bool.and_eq_true] at hnw; exact hnw.2),
          fun hcr => hcrB (by simp only [altsNatCoreReps, Bool.and_eq_true] at hcr; exact hcr.2),
          fun kc ρ J d => by rw [Fir.evalAlts_cons]; simp only [hk, ↓reduceIte]; exact hev kc ρ J d,
          fun kc ρ J d => by rw [FirEvalAltsWithinLimit_cons]; simp only [hk, ↓reduceIte]; exact hlim kc ρ J d⟩
    · intro hnone
      simp only [List.find?_cons] at hnone
      by_cases hk : k' = k
      · simp [beq_iff_eq.mpr hk] at hnone
      · simp only [beq_false_of_ne hk] at hnone
        obtain ⟨hevN, hlimN⟩ := ihNone hnone
        exact ⟨fun kc ρ J d => by rw [Fir.evalAlts_cons]; simp only [hk, ↓reduceIte]; exact hevN kc ρ J d,
               fun kc ρ J d => by rw [FirEvalAltsWithinLimit_cons]; simp only [hk, ↓reduceIte]; exact hlimN kc ρ J d⟩

omit [Field F] [DecidableEq F] in
private theorem tOptE_none_inv_fwd {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep}
    {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {st st' : TState} {res : Option Lower.Expr}
    (h : tOptE cx fid fsh retR vm jenv nz offs loaded none st = .ok (res, st')) :
    res = none ∧ st' = st := by
  simp only [tOptE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

omit [Field F] [DecidableEq F] in
private theorem tOptE_some_inv_fwd {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep}
    {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {c : Code} {st st' : TState} {res : Option Lower.Expr}
    (h : tOptE cx fid fsh retR vm jenv nz offs loaded (some c) st = .ok (res, st')) :
    ∃ ce, tCodeE cx fid fsh retR vm jenv nz offs loaded c st = .ok (ce, st') ∧ res = some ce := by
  unfold tOptE at h
  obtain ⟨ce, s1, hc, h⟩ := tBind_ok_inv h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ce, hc, rfl⟩

private theorem evalExprN_load_ptr_data_fwd {P : Program} {cert : ShapeCert} {feat : Features}
    {world : World F} {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {x : Var} {nx : String} {d : Nat}
    (hlook : vm.lookup x = some (nx, .data d))
    (hptr : dataIsPtr P cert feat d = true)
    (henv : TEnvRel P cert feat h fsh vm ρ locals)
    (hcov : LocalsBound locals nx) :
    ∃ vx node,
      ρ.get? x = some vx ∧
      TVRDataNode P cert feat h d vx node ∧
      EvalExprN world 0 [] locals (qualifyExprF F (.load (vE nx))) h node h := by
  obtain ⟨wx, hloc⟩ := hcov
  obtain ⟨vx, hρx, htvr⟩ := henv.rel x nx (.data d) wx hlook hloc
  cases htvr with
  | dataVal hnp => rw [hptr] at hnp; cases hnp
  | dataPtrVal _ hat hdata hctor atIdx keyEq harity flLen hfields =>
    refine ⟨_, _, hρx, ⟨_, _, _, _, _, _, _, hdata, hctor, atIdx, keyEq, harity, flLen, hfields, rfl, rfl⟩, ?_⟩
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    exact .load (.var hloc) (by simp [loadValue, hat, Value.type, pure, Except.pure, bind, Except.bind])

/-! #### Clock-Indexed Join-Point Relation (`TJEnvFwdRel`) & Code/Function Invariants -/

/-- Forward clock-indexed join-point stack relation:
every `(ji, je)` entry connects a lowered lifted join point `ji` to its FIR `JEntry` `je`.
When `je.charged = false`, `ji` simulates any jump at clock `k1 ≤ k`;
when `je.charged = true` (recursive self-jump), `ji` simulates any jump at clock `k1 < k`. -/
inductive TJEnvFwdRel (P : Program) (cert : ShapeCert) (feat : Features)
    (enums : String → Option Aiur.EnumDecl) (world : World F) :
    Nat → Heap F → FunShapes → List TJEntry → List Fir.JEntry → Environment F Nat → Prop where
  | nil {k : Nat} {h : Heap F} {fsh : FunShapes} {locals : Environment F Nat} :
      TJEnvFwdRel P cert feat enums world k h fsh [] [] locals
  | cons {k : Nat} {h : Heap F} {fsh : FunShapes} {ji : TJEntry} {jrest : List TJEntry}
      {je : Fir.JEntry} {Jrest : List Fir.JEntry} {locals localsDef : Environment F Nat}
      (idEq : ji.id = je.id)
      (fnQual : qualifyName ji.fnName = qualified ji.fnName)
      (paramsOk : ParamsOk fsh je.params (fsh.join je.id))
      (repsEq : ji.paramReps = je.params.map fun p => repOf P cert feat (fsh.var p))
      (retEq : ji.retRep = repOf P cert feat fsh.ret)
      (capAgree : CapAgree (ji.capVars.map Prod.fst) localsDef locals)
      (complete : ∀ k1, (if je.charged then k1 < k else k1 ≤ k) →
        ∀ h1, Heap.Extends h h1 →
        ∀ capWs vs ws v,
          EvalCapArgs localsDef (ji.capVars.map Prod.fst) capWs →
          TVRs P cert feat h1 ji.paramReps vs ws →
          ValsOk cert dummyEnc (fsh.join je.id) vs →
          Fir.eval P k1 (Fir.bindAll je.env je.params vs) (je.after Jrest) je.body = .ok v →
          FirEvalWithinLimit P k1 (Fir.bindAll je.env je.params vs) (je.after Jrest) je.body →
          ∃ d w h2, Heap.Extends h1 h2 ∧
            EvalFnN world d (qualified ji.fnName) (capWs ++ ws) h1 w h2 ∧
            TVR P cert feat h2 (repOf P cert feat fsh.ret) v w)
      (tail : TJEnvFwdRel P cert feat enums world k h fsh jrest Jrest locals) :
      TJEnvFwdRel P cert feat enums world k h fsh (ji :: jrest) (je :: Jrest) locals

private theorem TJEnvFwdRel.extend {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {k : Nat} {h h' : Heap F} (ext : Heap.Extends h h')
    {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry} {locals : Environment F Nat}
    (hr : TJEnvFwdRel P cert feat enums world k h fsh jenv J locals) :
    TJEnvFwdRel P cert feat enums world k h' fsh jenv J locals := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca comp _ ih =>
    exact .cons idEq fnQual pOk rEq retEq ca
      (fun k1 hk1 h1 ext1 => comp k1 hk1 h1 (ext.trans ext1)) ih

private theorem TJEnvFwdRel.mono_clock {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat}
    (hr : TJEnvFwdRel P cert feat enums world k₂ h fsh jenv J locals) :
    TJEnvFwdRel P cert feat enums world k₁ h fsh jenv J locals := by
  induction hr with
  | nil => exact .nil
  | @cons _ _ je _ _ _ idEq fnQual pOk rEq retEq ca comp _ ih =>
    refine .cons idEq fnQual pOk rEq retEq ca (fun k' hk' => comp k' ?_) ih
    cases hch : je.charged with
    | true =>
      simp only [hch, ↓reduceIte] at hk' ⊢
      exact Nat.lt_of_lt_of_le hk' hle
    | false =>
      simp only [hch, Bool.false_eq_true, ↓reduceIte] at hk' ⊢
      exact Nat.le_trans hk' hle

private theorem TJEnvFwdRel.cons_unused {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {k : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat} {nx : String} {wx : SourceValue F}
    (hfresh : nx ∉ jenv.flatMap fun je => je.capVars.map Prod.fst)
    (hr : TJEnvFwdRel P cert feat enums world k h fsh jenv J locals) :
    TJEnvFwdRel P cert feat enums world k h fsh jenv J ((nx, wx) :: locals) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca comp _ ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at hfresh
    exact .cons idEq fnQual pOk rEq retEq (ca.cons_unused hfresh.1) comp (ih hfresh.2)

private theorem TJEnvFwdRel.of_capZip {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {k : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat} {capNames : List String} {capVals : List (SourceValue F)}
    (hnd : capNames.Nodup) (hcap : EvalCapArgs locals capNames capVals)
    (hr : TJEnvFwdRel P cert feat enums world k h fsh jenv J locals) :
    TJEnvFwdRel P cert feat enums world k h fsh jenv J (capNames.zip capVals) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca comp _ ih =>
    exact .cons idEq fnQual pOk rEq retEq (ca.of_capZip hnd hcap) comp (ih hcap)

private theorem TJEnvFwdRel.append_right {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {k : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {base extra : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ jenv.flatMap fun je => je.capVars.map Prod.fst)
    (hr : TJEnvFwdRel P cert feat enums world k h fsh jenv J base) :
    TJEnvFwdRel P cert feat enums world k h fsh jenv J (base ++ extra) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk rEq retEq ca comp _ ih =>
    exact .cons idEq fnQual pOk rEq retEq
      (ca.append_right (fun p hp hm => hdisj p hp (List.mem_append_left _ hm)))
      comp
      (ih (fun p hp hm => hdisj p hp (List.mem_append_right _ hm)))

private theorem TJEnvFwdRel.find_lookup {P : Program} {cert : ShapeCert} {feat : Features}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {k : Nat} {h : Heap F} {fsh : FunShapes} {jenv : List TJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat}
    (hr : TJEnvFwdRel P cert feat enums world k h fsh jenv J locals)
    {j : JoinId} {ji : TJEntry} (hfind : jenv.find? (·.id == j) = some ji) :
    ∃ je Jrest localsDef,
      lookupJ j J = some (je, Jrest) ∧
      qualifyName ji.fnName = qualified ji.fnName ∧
      ParamsOk fsh je.params (fsh.join j) ∧
      ji.paramReps = je.params.map (fun p => repOf P cert feat (fsh.var p)) ∧
      CapAgree (ji.capVars.map Prod.fst) localsDef locals ∧
      (∀ k1, (if je.charged then k1 < k else k1 ≤ k) →
        ∀ h1, Heap.Extends h h1 →
        ∀ capWs vs ws v,
          EvalCapArgs localsDef (ji.capVars.map Prod.fst) capWs →
          TVRs P cert feat h1 ji.paramReps vs ws →
          ValsOk cert dummyEnc (fsh.join j) vs →
          Fir.eval P k1 (Fir.bindAll je.env je.params vs) (je.after Jrest) je.body = .ok v →
          FirEvalWithinLimit P k1 (Fir.bindAll je.env je.params vs) (je.after Jrest) je.body →
          ∃ d w h2, Heap.Extends h1 h2 ∧
            EvalFnN world d (qualified ji.fnName) (capWs ++ ws) h1 w h2 ∧
            TVR P cert feat h2 (repOf P cert feat fsh.ret) v w) := by
  induction hr with
  | nil => simp at hfind
  | @cons ji' jrest je' Jrest loc' locDef' idEq fnQual pOk rEq _ ca comp _ ih =>
    simp only [List.find?_cons] at hfind
    by_cases hEq : ji'.id = j
    · simp only [beq_iff_eq.mpr hEq, Option.some.injEq] at hfind
      subst hfind
      have hjeId : je'.id = j := idEq.symm.trans hEq
      refine ⟨je', Jrest, locDef', by simp [lookupJ, hjeId], fnQual, hjeId ▸ pOk, rEq, ca, ?_⟩
      simpa [hjeId] using comp
    · simp only [beq_false_of_ne hEq] at hfind
      obtain ⟨je, Jrest', locDef, hlook, hq, hp, hre, hca, hco⟩ := ih hfind
      have hneJe : je'.id ≠ j := fun h => hEq (idEq.trans h)
      exact ⟨je, Jrest', locDef, by simp [lookupJ, hneJe, hlook], hq, hp, hre, hca, hco⟩

/-- Clock-indexed function-level forward simulation invariant. -/
def TFunFwdAt (P : Program) (cert : ShapeCert) (feat : Features)
    (world : World F) (k : Nat) : Prop :=
  ∀ (k' : Nat), k' ≤ k →
    ∀ (f : FunId) (fd : Fun),
      P.fun? f = some fd → f < P.size →
      ∀ (vs : List Fir.Val) (ws : List (SourceValue F)) (h : Heap F) (v : Fir.Val),
        TVRs P cert feat h ((fd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn f).var p)) vs ws →
        ValsOk cert dummyEnc (cert.fn f).params vs →
        Fir.evalCall P k' f vs = .ok v →
        FirEvalCallWithinLimit P k' f vs →
        ∃ d w h', Heap.Extends h h' ∧
          EvalFnN world d (qualified (funName f)) ws h w h' ∧
          TVR P cert feat h' (repOf P cert feat (cert.fn f).ret) v w

/-- Clock-indexed code-level forward simulation invariant, for code that is narrow-free
(`codeNarrowFree`: no branch narrowing after a `Nat` bound test), as the gate
`noNatBoundNarrowing` guarantees for every function body. -/
def TCodeFwdAt (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (enums : String → Option Aiur.EnumDecl) (world : World F) (k : Nat) : Prop :=
  ∀ (fid : FunId) (fsh : FunShapes) (retR : Rep)
    (vm : TVarMap) (jenv : List TJEntry) (nz : List Var) (offs : OffMap) (loaded : LoadedMap)
    (c : Code) (st st' : TState) (e : Lower.Expr)
    (ρ : Env) (J : List Fir.JEntry) (locals : Environment F Nat)
    (h : Heap F) (v : Fir.Val),
    let feat := scanFeatures P
    retR = repOf P cert feat fsh.ret →
    isNatCoreRep retR = true →
    CodeOk P cert fsh c →
    codeParamsNodup c = true →
    codeNoWordPrims c = true →
    codeNatCoreReps P cert feat fsh c = true →
    codeNarrowFree P cert fsh c = true →
    TVarMapNatCore vm →
    (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, isNatCoreRep pr = true) →
    tCodeE { P, cert, feat, sched } fid fsh retR vm jenv nz offs loaded c st = .ok (e, st') →
    DemandLe st'.demand lp.demand →
    AllLocalLt st.nextLocal (vm.map fun p => p.2.1) →
    AllLocalLt st.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
    AllLocalLt st.nextLocal (offs.map fun p => p.2.1) →
    AllLocalLt st.nextLocal (loaded.map fun p => p.2.1) →
    AllLocalLt st.nextLocal (locals.map Prod.fst) →
    (∀ g ∈ st'.lifted,
      isCleanNoU32 g.body = true ∧
      WorldProvidesFnWellFormed enums world (qualified g.name)
        (g.params.map fun (nm, ty) => (nm, tyToCore ty))
        (qualifyExprF F (Peephole.rewriteExpr g.body))) →
    EnvOk cert dummyEnc fsh ρ →
    TEnvRel P cert feat h fsh vm ρ locals →
    ScopeValsOk P cert feat enums vm jenv locals →
    ScopeCovered sched.filterJpCaptures vm jenv locals c →
    TJEnvFwdRel P cert feat enums world k h fsh jenv J locals →
    NzRel ρ nz →
    OffsFwdRel ρ locals offs →
    LoadedRel P cert feat h ρ vm locals loaded →
    Fir.eval P k ρ J c = .ok v →
    FirEvalWithinLimit P k ρ J c →
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert feat h' retR v w

private theorem tFunFwd_of_tCodeFwd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F) (fw : TypedForwardWorld P cert sched lp enums world)
    (hcore : coreProgram P cert = true) {k : Nat}
    (hCode : ∀ k' < k, TCodeFwdAt P cert sched lp enums world k') :
    TFunFwdAt P cert (scanFeatures P) world k := by
  intro k' hk' f fd hfun hsz vs ws h v htvrs hvsOk hcall hlim
  have hchk := coreProgram_checked hcore
  obtain ⟨_, hnd, _⟩ := typedLowerProgram_inv fw.lowered
  have hdataObj := dataFieldsNeedObj_of_lowerProgram fw.lowered
  obtain ⟨hpsOk, hbodyOk⟩ := hchk.funs f fd hfun
  obtain ⟨hpsNodup, hcodeNd, hcodeNoW, hretCore, hparamCore, hcodeCore⟩ :=
    coreProgram_funInfo hcore hfun hsz
  obtain ⟨baseIdx, stIn, stOut, body, hnl, _, hcode, hdemLp, hparamObj, hbodyClean, hprovMain, hprovLifted⟩ :=
    fw.hasFun_fwd hcore hfun hsz
  set feat := scanFeatures P
  set fsh := cert.fn f
  set ps := fd.params.map Prod.fst
  set paramReps := ps.map fun p => repOf P cert feat (fsh.var p)
  set pns := (List.range fd.params.length).map fun idx => localName (baseIdx + idx)
  set initOffs : OffMap :=
    (ps.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
      match r with | .nat _ => some (p, (nm, 0)) | _ => none
  have hpnsLen : ps.length = pns.length := by simp [ps, pns]
  have hpnsNodup : pns.Nodup :=
    List.Nodup.map (fun _ _ heq => by have := localName_inj heq; omega) List.nodup_range
  have hvslen : vs.length = fd.params.length := by
    have := htvrs.length_eq
    simp only [paramReps, ps, List.length_map] at this
    omega
  have hwslen : ws.length = fd.params.length := by
    have := htvrs.length_eq
    simp only [paramReps, ps, List.length_map] at this
    omega
  -- `k'` must be positive because `Fir.evalCall P 0 f vs = .timeout`.
  cases k' with
  | zero =>
    rw [Fir.evalCall_of P 0 hfun] at hcall
    simp [Fir.callFun, hvslen, Sem.later] at hcall
  | succ kPred =>
    have hkPredLt : kPred < k := Nat.lt_of_succ_le hk'
    rw [Fir.evalCall_of P (kPred + 1) hfun] at hcall
    simp only [Fir.callFun, hvslen, ↓reduceIte, Sem.later] at hcall
    rw [FirEvalCallWithinLimit_of] at hlim
    simp only [hfun, hvslen, ↓reduceIte] at hlim
    -- Prepare `ws` type and well-formedness proofs for `WorldProvidesFnWellFormed`.
    have hwsTys : ws.map Value.type =
        ((pns.zip paramReps).map fun (nm, r) => (nm, repCoreTy P cert feat r)).map Prod.snd := by
      rw [TVRs_types_eq htvrs]
      have hlenR : pns.length = paramReps.length := by simp [pns, paramReps, ps]
      have hsnd : (pns.zip paramReps).map Prod.snd = paramReps := List.map_snd_zip (Nat.le_of_eq hlenR.symm)
      conv_lhs => rw [← hsnd]
      rw [List.map_map, List.map_map]
      rfl
    have hparamObjR : ∀ r ∈ paramReps, r = .obj → lp.demand.needObj = true := by
      intro r hr hobj
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      exact hparamObj p hp hobj
    have hparamValidData : ∀ r ∈ paramReps, ∀ did, r = .data did → validData P cert did = true := by
      intro r hr did hEq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
      exact repOf_eq_data_valid_fwd hEq
    have hwsWf : (ws.map (Generic.wellFormed enums)).all id = true :=
      TVRs_wellFormed fw.enumsOk hdataObj hparamObjR hparamValidData htvrs
    have hparamFst : (((pns.zip paramReps).map fun (nm, r) => (nm, repCoreTy P cert feat r)).map Prod.fst) = pns := by
      rw [List.map_map]
      have hlenR : pns.length = paramReps.length := by simp [pns, paramReps, ps]
      change (pns.zip paramReps).map Prod.fst = pns
      exact List.map_fst_zip (Nat.le_of_eq hlenR)
    -- Construct all invariants for `fd.body` at `kPred < k`.
    have hRunBody : ∃ dBody w h', Heap.Extends h h' ∧
        EvalExprN world dBody [] (pns.zip ws) (qualifyExprF F (Peephole.rewriteExpr body)) h w h' ∧
        TVR P cert feat h' (repOf P cert feat fsh.ret) v w := by
      have henv0 : TEnvRel P cert feat h fsh [] .leaf [] :=
        { rep_eq := (fun _ _ _ h0 => by cases h0), rel := (fun _ _ _ _ h0 _ => by cases h0) }
      have henv : TEnvRel P cert feat h fsh (bindTVm [] ps (pns.zip paramReps))
          (Fir.bindAll .leaf ps vs) (pns.zip ws) := by
        simpa using TEnvRel.bindTVm_append hpnsLen hpnsNodup (by simp) (by simp) henv0 htvrs
      have hvmCore : TVarMapNatCore (bindTVm [] ps (pns.zip paramReps)) := by
        intro x nx r hl
        rcases bindTVm_mem_fwd (mem_of_lookup_eq_some_fwd hl) with h1 | ⟨_, _, nr, hnr, hEq⟩
        · cases h1
        · obtain ⟨_, hnrEq⟩ := Prod.mk.inj hEq
          have hrEq : r = nr.2 := congrArg Prod.snd hnrEq
          obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hnr).2
          rw [hrEq, ← hqEq]; exact hparamCore q hq
      have hpnsLt : AllLocalLt stIn.nextLocal pns := by
        intro s hs
        simp only [pns, List.mem_map, List.mem_range] at hs
        obtain ⟨idx, hidx, rfl⟩ := hs
        exact ⟨baseIdx + idx, by omega, rfl⟩
      have hlocVm : AllLocalLt stIn.nextLocal ((bindTVm [] ps (pns.zip paramReps)).map fun p => p.2.1) := by
        apply AllLocalLt_bindTVm_fwd (n := 0) (by intro s hs; cases hs) _ (Nat.zero_le _)
        intro s hs
        obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs
        exact hpnsLt _ (List.of_mem_zip hnr).1
      have hlocLocals : AllLocalLt stIn.nextLocal ((pns.zip ws).map Prod.fst) := by
        rw [List.map_fst_zip (by simp [pns, hwslen])]
        exact hpnsLt
      have hScopeVals : ScopeValsOk P cert feat enums (bindTVm [] ps (pns.zip paramReps)) [] (pns.zip ws) := by
        refine ⟨fun p hp => ?_, fun _ h => by cases h⟩
        rcases bindTVm_mem_fwd hp with h1 | ⟨_, _, nr, hnr, rfl⟩
        · cases h1
        · exact localValOk_zip_pns fw.enumsOk hdataObj (by simp [pns, paramReps, ps]) hpnsNodup
            hparamObjR hparamValidData htvrs nr hnr
      have hScopeCov : ScopeCovered sched.filterJpCaptures (bindTVm [] ps (pns.zip paramReps)) [] (pns.zip ws) fd.body := by
        apply scopeCovered_of_allVm
        intro nm hnm
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnm
        rcases bindTVm_mem_fwd hp with h1 | ⟨_, _, nr, hnr, rfl⟩
        · cases h1
        · apply localsBound_of_mem_map_fst
          rw [List.map_fst_zip (by simp [pns, hwslen])]
          exact (List.of_mem_zip hnr).1
      have hEnvOk : EnvOk cert dummyEnc fsh (Fir.bindAll .leaf ps vs) :=
        Fir.Proof.Shape.envOk_bindAll ps fsh.params vs .leaf (Fir.Proof.Shape.envOk_leaf cert dummyEnc fsh)
          hpsOk hvsOk
      have hoffs : OffsFwdRel (Fir.bindAll .leaf ps vs) (pns.zip ws) initOffs := by
        have hraw := OffsFwdRel.of_initOffs (ρ := .leaf) (base := ([] : Environment F Nat)) (fsh := fsh)
          hpsNodup hpnsLen hpnsNodup (by simp) htvrs
        rw [List.nil_append] at hraw
        have hfmEq :
            ((ps.zip (pns.zip (ps.map fun p => repOf P cert feat (fsh.var p)))).filterMap
              fun (p, nm, r) => match r with | .nat _ => some (p, (nm, 0)) | _ => none) = initOffs := by
          apply congrArg (List.filterMap · _)
          funext ⟨p, nm, r⟩
          cases r <;> rfl
        exact hfmEq ▸ hraw
      obtain ⟨dBody, w, h', ext', evBody, htvr⟩ :=
        hCode kPred hkPredLt f fsh (repOf P cert feat fsh.ret)
          (bindTVm [] ps (pns.zip paramReps)) [] [] initOffs [] fd.body stIn stOut body
          (Fir.bindAll .leaf ps vs) [] (pns.zip ws) h v
          rfl hretCore hbodyOk hcodeNd hcodeNoW hcodeCore (coreProgram_codeNarrowFree hcore hfun hsz)
          hvmCore (fun _ hm => by cases hm)
          hcode hdemLp hlocVm (fun _ hm => by simp at hm) (AllLocalLt_initOffs_fwd hpnsLt)
          (fun _ hm => by simp at hm) hlocLocals hprovLifted hEnvOk henv hScopeVals hScopeCov .nil
          (fun _ hx => by cases hx) hoffs .nil hcall hlim
      exact ⟨dBody, w, h', ext', evalExprN_to_rewriteExpr_clean hbodyClean evBody, htvr⟩
    rcases hprovMain with hprovDirect | ⟨w, p0, p1, hpnsWLen, hpnsDrop, hwMem, hwFid, hprovWrap, hprovSlow⟩
    · obtain ⟨dBody, wOut, h', ext', evBodyR, htvr⟩ := hRunBody
      have hprep := hprovDirect ws hwsTys hwsWf
      rw [hparamFst] at hprep
      exact ⟨dBody, wOut, h', ext', .intro hprep evBodyR, htvr⟩
    · have hPlanOk := discoverPtrEqPlan_checked P cert feat sched
      unfold checkPtrEqPlan at hPlanOk
      simp only [Bool.and_eq_true, List.all_eq_true] at hPlanOk
      obtain ⟨hrefl, hallWraps⟩ := hPlanOk
      have hwrap : checkWrapSpec P cert feat (discoverPtrEqPlan P cert feat sched).cands w = true :=
        hallWraps w hwMem
      have hwrap' := hwrap
      unfold checkWrapSpec at hwrap'
      simp only [Bool.and_eq_true, hwFid, hfun, beq_iff_eq] at hwrap'
      obtain ⟨⟨⟨⟨_, _⟩, hsigCheck⟩, _⟩, _⟩ := hwrap'
      obtain ⟨hfdLen, hdropCheck⟩ := hsigCheck
      have hpsDropEq : (fd.params.map Prod.fst).drop w.prefixLen = ps.drop w.prefixLen := rfl
      rw [hpsDropEq] at hdropCheck
      cases hpsDrop : ps.drop w.prefixLen with
      | nil => simp [hpsDrop] at hdropCheck
      | cons pa r0 =>
        cases r0 with
        | nil => simp [hpsDrop] at hdropCheck
        | cons pb r1 =>
          cases r1 with
          | cons _ _ => simp [hpsDrop] at hdropCheck
          | nil =>
            simp only [hpsDrop, Bool.and_eq_true, beq_iff_eq] at hdropCheck
            obtain ⟨⟨hrepA, hrepB⟩, hrepRet⟩ := hdropCheck
            have hparamRepsDrop : paramReps.drop w.prefixLen = [.data w.dataId, .data w.dataId] := by
              simp only [paramReps, ← List.map_drop, hpsDrop, List.map_cons, List.map_nil, fsh]
              rw [hrepA, hrepB]
            have htvrsDrop := htvrs.drop w.prefixLen
            rw [hparamRepsDrop] at htvrsDrop
            generalize hvsDrop : vs.drop w.prefixLen = vsD at htvrsDrop
            generalize hwsDrop : ws.drop w.prefixLen = wsD at htvrsDrop
            cases htvrsDrop with
            | @cons _ _ v1 _ w1 _ htvr1 htvrsDrop2 =>
              cases htvrsDrop2 with
              | @cons _ _ v2 _ w2 _ htvr2 htvrsDrop3 =>
                cases htvrsDrop3 with
                | nil =>
                            have hpnsEq : pns.take w.prefixLen ++ [p0, p1] = pns := by
                              rw [← hpnsDrop, List.take_append_drop]
                            have hvsEq : vs.take w.prefixLen ++ [v1, v2] = vs := by
                              rw [← hvsDrop, List.take_append_drop]
                            have hwsEq : ws.take w.prefixLen ++ [w1, w2] = ws := by
                              rw [← hwsDrop, List.take_append_drop]
                            have hpfxVLen : (vs.take w.prefixLen).length = w.prefixLen := by
                              rw [List.length_take]; omega
                            have hpfxWLen : (pns.take w.prefixLen).length = (ws.take w.prefixLen).length := by
                              rw [List.length_take, List.length_take]; simp [pns]; omega
                            have hprepW : world.prepare (qualified (funName w.fid)) (ws.take w.prefixLen ++ [w1, w2]) =
                                .ok ([], (pns.take w.prefixLen ++ [p0, p1]).zip (ws.take w.prefixLen ++ [w1, w2]),
                                  qualifyExprF F (Peephole.rewriteExpr (ptrEqWrapperBody w (pns.take w.prefixLen ++ [p0, p1]) p0 p1))) := by
                              rw [hpnsEq, hwsEq, hwFid]
                              have hpr := hprovWrap ws hwsTys hwsWf
                              rwa [hparamFst] at hpr
                            have hcallFull : Fir.evalCall P (kPred + 1) w.fid (vs.take w.prefixLen ++ [v1, v2]) = .ok v := by
                              rw [hvsEq, hwFid, Fir.evalCall_of P (kPred + 1) hfun]
                              simp only [Fir.callFun, hvslen, ↓reduceIte, Sem.later]
                              exact hcall
                            have hres := evalFnN_ptrEqWrapper_fwd fc.toFieldCompatible hchk hnd hrefl hwrap
                              (hpnsEq.symm ▸ hpnsNodup) hpfxVLen hpfxWLen htvr1 htvr2
                              (by rw [hvsEq, hwFid]; exact hvsOk) hcallFull hprepW (fun _ => by
                                obtain ⟨dBody, wOut, h', ext', evBodyR, htvr⟩ := hRunBody
                                have hprS := hprovSlow ws hwsTys hwsWf
                                rw [hparamFst] at hprS
                                refine ⟨dBody, wOut, h', ext', ?_, ?_⟩
                                · rw [hwsEq, hwFid]; exact .intro hprS evBodyR
                                · exact hrepRet ▸ htvr)
                            obtain ⟨dOut, wOut, h', ext', evWrap, htvrOut⟩ := hres
                            rw [hwsEq, hwFid] at evWrap
                            exact ⟨dOut, wOut, h', ext', evWrap, hrepRet.symm ▸ htvrOut⟩

private theorem evalArgsN_append_fwd {world : World F} {locals : Environment F Nat}
    {d : Nat} :
    ∀ {es1 es2 : List (Aiur.Generic.Expr F)} {ws1 ws2 : List (SourceValue F)}
      {hA hB hC : Heap F},
      EvalArgsN world d [] locals es1 hA ws1 hB →
      EvalArgsN world d [] locals es2 hB ws2 hC →
      EvalArgsN world d [] locals (es1 ++ es2) hA (ws1 ++ ws2) hC
  | [], _, [], _, _, _, _, .nil, e2 => e2
  | _ :: _, _, _ :: _, _, _, _, _, .cons hd tl, e2 => .cons hd (evalArgsN_append_fwd tl e2)

/-- **Master Constructive Forward Simulation Theorem for `TypedLower.tCodeE`** across all
FIR clocks `k` (handling `.bind` with/without `preloadProj?`, `.call`, `.jp` with
`filterJpCaptures = true | false` and recursion, `.jmp` charged/uncharged, `.case`
across all core scrutinees, `.ret`, `.tcall`, and `.trap`). -/
theorem eval_tCodeE_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F) (fw : TypedForwardWorld P cert sched lp enums world)
    (hcore : coreProgram P cert = true) :
    ∀ k : Nat, TCodeFwdAt P cert sched lp enums world k := by
  have hchk := coreProgram_checked hcore
  have hwf := hchk.wf
  obtain ⟨hkeys, _, _⟩ := typedLowerProgram_inv fw.lowered
  have hdatas := coreProgram_datasNatCoreReps hcore
  have hdataObj := dataFieldsNeedObj_of_lowerProgram fw.lowered
  set feat := scanFeatures P
  set cx : TCx := { P, cert, feat, sched }
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihK =>
    have hFunFwd : TFunFwdAt P cert feat world k :=
      tFunFwd_of_tCodeFwd fc fw hcore ihK
    have byMeas : ∀ (m : Nat) (c : Code) (J : List Fir.JEntry),
        c.size + Fir.jweight J = m →
        ∀ fid fsh retR vm jenv nz offs loaded st st' e ρ locals h v,
          retR = repOf P cert feat fsh.ret →
          isNatCoreRep retR = true →
          CodeOk P cert fsh c →
          codeParamsNodup c = true →
          codeNoWordPrims c = true →
          codeNatCoreReps P cert feat fsh c = true →
          codeNarrowFree P cert fsh c = true →
          TVarMapNatCore vm →
          (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, isNatCoreRep pr = true) →
          tCodeE cx fid fsh retR vm jenv nz offs loaded c st = .ok (e, st') →
          DemandLe st'.demand lp.demand →
          AllLocalLt st.nextLocal (vm.map fun p => p.2.1) →
          AllLocalLt st.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
          AllLocalLt st.nextLocal (offs.map fun p => p.2.1) →
          AllLocalLt st.nextLocal (loaded.map fun p => p.2.1) →
          AllLocalLt st.nextLocal (locals.map Prod.fst) →
          (∀ g ∈ st'.lifted,
            isCleanNoU32 g.body = true ∧
            WorldProvidesFnWellFormed enums world (qualified g.name)
              (g.params.map fun (nm, ty) => (nm, tyToCore ty))
              (qualifyExprF F (Peephole.rewriteExpr g.body))) →
          EnvOk cert dummyEnc fsh ρ →
          TEnvRel P cert feat h fsh vm ρ locals →
          ScopeValsOk P cert feat enums vm jenv locals →
          ScopeCovered sched.filterJpCaptures vm jenv locals c →
          TJEnvFwdRel P cert feat enums world k h fsh jenv J locals →
          NzRel ρ nz →
          OffsFwdRel ρ locals offs →
          LoadedRel P cert feat h ρ vm locals loaded →
          Fir.eval P k ρ J c = .ok v →
          FirEvalWithinLimit P k ρ J c →
          ∃ d w h', Heap.Extends h h' ∧
            EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
            TVR P cert feat h' retR v w := by
      intro m
      induction m using Nat.strongRecOn with
      | _ m ihM =>
        intro c J hmeas fid fsh retR vm jenv nz offs loaded st st' e ρ locals h v
          hretEq hretCore hCodeOk hcpNd hnoW hcoreCode hnf hvmCore hjCore hcode hdemLp
          hlocVm hlocJ hlocOffs hlocLoaded hlocLocals hLifted hEnvOk henv hSVals hSCov hjenv
          hnz hoffs hloaded heval hlim
        cases c with
        | bind x rhs kCont =>
          cases codeOk_bind_inv_of_narrowFree hCodeOk hnf with
          | intro hrhsOk hkOk =>
            unfold tCodeE at hcode
            obtain ⟨s1, hle1, _, _, hrxObj, hcode⟩ := markRep_step_inv_fwd hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            simp only [codeParamsNodup, codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hcpNd hnoW hcoreCode
            have hrxCore : isNatCoreRep (repOf P cert feat (fsh.var x)) = true := hcoreCode.1
            have hkMeas : kCont.size + Fir.jweight J < m := by rw [← hmeas]; simp [Code.size]
            have hBindCore :
                ∀ (sPre : TState) (loc0 : Environment F Nat) (ld0 : LoadedMap)
                  (re : Lower.Expr) (xOff? : Option (String × Nat)) (s2 s4 : TState) (ke : Lower.Expr),
                  tRhsE cx vm nz offs ld0 rhs (cx.rep (fsh.var x)) sPre = .ok ((re, xOff?), s2) →
                  tCodeE cx fid fsh retR ((x, localName s2.nextLocal, cx.rep (fsh.var x)) :: vm) jenv
                    (nz.filter (· != x))
                    (match xOff? with
                      | some off => (x, off) :: offs.filter (·.1 != x)
                      | none => offs.filter (·.1 != x))
                    (ld0.filter (·.1 != x)) kCont { s2 with nextLocal := s2.nextLocal + 1 } = .ok (ke, s4) →
                  s4 = st' →
                  DemandLe s1.demand sPre.demand →
                  AllLocalLt sPre.nextLocal (vm.map fun p => p.2.1) →
                  AllLocalLt sPre.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
                  AllLocalLt sPre.nextLocal (offs.map fun p => p.2.1) →
                  AllLocalLt sPre.nextLocal (ld0.map fun p => p.2.1) →
                  AllLocalLt sPre.nextLocal (loc0.map Prod.fst) →
                  TEnvRel P cert feat h fsh vm ρ loc0 →
                  ScopeValsOk P cert feat enums vm jenv loc0 →
                  ScopeCovered sched.filterJpCaptures vm jenv loc0 (.bind x rhs kCont) →
                  TJEnvFwdRel P cert feat enums world k h fsh jenv J loc0 →
                  OffsFwdRel ρ loc0 offs →
                  LoadedRel P cert feat h ρ vm loc0 ld0 →
                  ∃ d w h', Heap.Extends h h' ∧
                    EvalExprN world d [] loc0 (qualifyExprF F (letE (localName s2.nextLocal) re ke)) h w h' ∧
                    TVR P cert feat h' retR v w := by
              intro sPre loc0 ld0 re xOff? s2 s4 ke hrhs hk hs4Eq hdem1Pre
                hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 hlocLoc0 henv0 hSVals0 hSCov0 hjenv0 hoffs0 hloaded0
              subst hs4Eq
              have hle2 := (tRhsE_spec hrhs).1
              have hle4 := (tCodeE_spec hk).1
              have hle3 : TStateLe s2 { s2 with nextLocal := s2.nextLocal + 1 } :=
                ⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩
              have hdemS2 : DemandLe s2.demand lp.demand :=
                (hle3.demand.trans hle4.demand).trans hdemLp
              have hrxObjLp : repOf P cert feat (fsh.var x) = .obj → lp.demand.needObj = true :=
                fun hobj => ((hdem1Pre.trans hle2.demand).trans hdemS2).needObj (hrxObj hobj)
              have hPreLeS2 : sPre.nextLocal ≤ s2.nextLocal := hle2.nextLocal
              have hfreshVm : localName s2.nextLocal ∉ vm.map fun p => p.2.1 :=
                (hlocVm0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshJ : localName s2.nextLocal ∉ jenv.flatMap fun je => je.capVars.map Prod.fst :=
                (hlocJ0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshOffs : localName s2.nextLocal ∉ offs.map fun p => p.2.1 :=
                (hlocOffs0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshLoaded : localName s2.nextLocal ∉ ld0.map fun p => p.2.1 :=
                (hlocLoaded0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshLoc0 : localName s2.nextLocal ∉ loc0.map Prod.fst :=
                (hlocLoc0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hvmCore' : TVarMapNatCore ((x, localName s2.nextLocal, repOf P cert feat (fsh.var x)) :: vm) := by
                intro y ny ry hl
                by_cases hyx : y = x
                · subst hyx
                  simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
                  exact hl.2 ▸ hrxCore
                · simp only [List.lookup, beq_false_of_ne hyx] at hl
                  exact hvmCore y ny ry hl
              have hlocVm' : AllLocalLt (s2.nextLocal + 1)
                  (((x, localName s2.nextLocal, repOf P cert feat (fsh.var x)) :: vm).map fun p => p.2.1) := by
                intro s hs
                simp only [List.map_cons, List.mem_cons] at hs
                rcases hs with rfl | htl
                · exact ⟨s2.nextLocal, by omega, rfl⟩
                · exact hlocVm0.mono (Nat.le_trans hPreLeS2 (Nat.le_succ _)) s htl
              have hStepBind : ∀ (d1 : Nat) (v1 : Fir.Val) (w1 : SourceValue F) (h1 : Heap F),
                  Heap.Extends h h1 →
                  EvalExprN world d1 [] loc0 (qualifyExprF F re) h w1 h1 →
                  TVR P cert feat h1 (repOf P cert feat (fsh.var x)) v1 w1 →
                  ValOk cert dummyEnc (fsh.var x) v1 →
                  (∀ baseNm offD, xOff? = some (baseNm, offD) →
                    ∃ n, v1 = .lit (.nat n) ∧ n + offD < natLimit ∧
                      loc0.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) →
                  Fir.eval P k (ρ.insert x v1) J kCont = .ok v →
                  FirEvalWithinLimit P k (ρ.insert x v1) J kCont →
                  ∃ d w h', Heap.Extends h h' ∧
                    EvalExprN world d [] loc0 (qualifyExprF F (letE (localName s2.nextLocal) re ke)) h w h' ∧
                    TVR P cert feat h' retR v w := by
                intro d1 v1 w1 h1 ext1 evRhs htvr1 hv1Ok hxOff hevK hlimK
                have hw1Ty : w1.type = repCoreTy P cert feat (repOf P cert feat (fsh.var x)) :=
                  TVR_type_eq htvr1
                have hw1Wf : Generic.wellFormed enums w1 = true :=
                  TVR_wellFormed fw.enumsOk hdataObj hrxObjLp (fun _ hEq => repOf_eq_data_valid_fwd hEq) htvr1
                have hlocLoc1 : AllLocalLt (s2.nextLocal + 1) (((localName s2.nextLocal, w1) :: loc0).map Prod.fst) := by
                  intro s hs
                  simp only [List.map_cons, List.mem_cons] at hs
                  rcases hs with rfl | htl
                  · exact ⟨s2.nextLocal, by omega, rfl⟩
                  · exact hlocLoc0.mono (Nat.le_trans hPreLeS2 (Nat.le_succ _)) s htl
                have hlocOffs' : AllLocalLt (s2.nextLocal + 1)
                    ((match xOff? with
                      | some off => (x, off) :: offs.filter (·.1 != x)
                      | none => offs.filter (·.1 != x)).map fun (p : Var × String × Nat) => p.2.1) :=
                  AllLocalLt_offs_update_fwd hlocLoc0 hlocOffs0 (fun bNm d0 hEq => by
                    obtain ⟨_, _, _, hfind⟩ := hxOff bNm d0 hEq
                    exact List.mem_map.mpr ⟨(bNm, _), List.mem_of_find?_eq_some hfind, rfl⟩)
                    (Nat.le_trans hPreLeS2 (Nat.le_succ _))
                have hoffs' : OffsFwdRel (ρ.insert x v1) ((localName s2.nextLocal, w1) :: loc0)
                    (match xOff? with | some off => (x, off) :: offs.filter (·.1 != x) | none => offs.filter (·.1 != x)) := by
                  cases xOff? with
                  | none =>
                    exact hoffs0.update (x := x) (nx := localName s2.nextLocal) (v := v1)
                      (w1 := w1) (xOff? := none) hfreshOffs (fun _ _ h => by cases h)
                  | some off =>
                    exact hoffs0.update (x := x) (nx := localName s2.nextLocal) (v := v1)
                      (w1 := w1) (xOff? := some off) hfreshOffs (fun bNm d0 hEq => by
                        obtain ⟨n0, hvEq, hsum, hfind⟩ := hxOff bNm d0 hEq
                        have hbMem : bNm ∈ loc0.map Prod.fst :=
                          List.mem_map.mpr ⟨(bNm, _), List.mem_of_find?_eq_some hfind, rfl⟩
                        exact ⟨fun heq => hfreshLoc0 (heq ▸ hbMem), n0, hvEq, hsum, hfind⟩)
                obtain ⟨d2, w2, h2, ext2, evK, htvr2⟩ :=
                  ihM (kCont.size + Fir.jweight J) hkMeas kCont J rfl fid fsh retR _ jenv
                    (nz.filter (· != x))
                    (match xOff? with | some off => (x, off) :: offs.filter (·.1 != x) | none => offs.filter (·.1 != x))
                    (ld0.filter (·.1 != x)) { s2 with nextLocal := s2.nextLocal + 1 } s4 ke
                    (ρ.insert x v1) ((localName s2.nextLocal, w1) :: loc0) h1 v
                    hretEq hretCore hkOk hcpNd hnoW.2 hcoreCode.2 (codeNarrowFree_bind hnf) hvmCore' hjCore hk hdemLp
                    hlocVm' (hlocJ0.mono (Nat.le_trans hPreLeS2 (Nat.le_succ _))) hlocOffs'
                    (AllLocalLt_loaded_filter_fwd hlocLoaded0 (Nat.le_trans hPreLeS2 (Nat.le_succ _))) hlocLoc1 hLifted
                    (Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok)
                    ((henv0.extend ext1).cons_fresh hfreshVm rfl htvr1)
                    (scopeValsOk_cons_bind hfreshVm hfreshJ hw1Ty hw1Wf hSVals0)
                    (scopeCovered_bind_cont hSCov0)
                    ((hjenv0.extend ext1).cons_unused hfreshJ)
                    (hnz.filter_ne x v1) hoffs'
                    ((hloaded0.extend ext1).filter_bind hfreshLoaded) hevK hlimK
                refine ⟨max d1 d2, w2, h2, ext1.trans ext2, ?_, htvr2⟩
                simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                  Aiur.Generic.Pattern.map]
                exact mkF_let_bind (evRhs.mono (Nat.le_max_left _ _)) (evK.mono (Nat.le_max_right _ _))
              by_cases hcall : ∃ g as, rhs = .call g as
              · obtain ⟨g, as, rfl⟩ := hcall
                unfold tRhsE at hrhs
                dsimp only [cx] at hrhs
                cases hfun : P.fun? g with
                | none => simp only [hfun] at hrhs; exact False.elim (tLift_throw_elim hrhs (fun _ _ => rfl))
                | some gd =>
                  simp only [hfun] at hrhs
                  by_cases hsz : g < P.size
                  · simp only [hsz, ↓reduceIte] at hrhs
                    by_cases har : (as.length == gd.params.length) = true
                    · simp only [har, ↓reduceIte] at hrhs
                      obtain ⟨argEs, s2a, hmap, hrhs⟩ := tBind_ok_inv hrhs
                      obtain ⟨eCo, s2b, hco, hrhs⟩ := tBind_ok_inv hrhs
                      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
                      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
                      rw [Fir.eval_bindCall] at heval
                      rw [FirEvalWithinLimit_bindCall] at hlim
                      cases hvsEv : evalArgs ρ as with
                      | none => simp [hvsEv, Sem.Result.ofOption, Sem.Result.bind] at heval
                      | some vs =>
                        simp only [hvsEv, Sem.Result.ofOption, Sem.Result.bind_ok] at heval
                        simp only [hvsEv] at hlim
                        cases hcallRes : Fir.evalCall P k g vs with
                        | timeout | resource _ | trap | stuck => simp [hcallRes, Sem.Result.bind] at heval
                        | ok v1 =>
                          simp only [hcallRes, Sem.Result.bind_ok] at heval
                          simp only [hcallRes] at hlim
                          obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv dummyEnc hrhsOk
                          obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfun
                          have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var :=
                            paramsOk_eq_map_fwd hgParamsOk
                          obtain ⟨_, _, _, hgRetCore, hgParamCore, _⟩ := coreProgram_funInfo hcore hfun hsz
                          have hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs :=
                            Fir.Proof.Shape.argsSound hEnvOk as (cert.fn g).params vs hArgsOk hvsEv
                          have htargetsCore : ∀ r ∈ ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p)),
                              isNatCoreRep r = true := by
                            intro r hr; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; exact hgParamCore p hp
                          have htokArgs : ∀ i (hi : i < ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p)).length)
                              (hvi : i < vs.length),
                              FwdTargetOk P cert feat (((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p))[i]) vs[i] := by
                            intro i hi hvi
                            have hσLen : i < (cert.fn g).params.length := by
                              rw [hgParamsEq]; simp only [List.length_map] at hi ⊢; exact hi
                            have hσGet := List.getElem?_eq_getElem hσLen
                            have hvGet := List.getElem?_eq_getElem hvi
                            have hvok := Fir.Proof.Shape.valsOk_get _ _ hvsOk i _ _ hσGet hvGet
                            have hEqRep : ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p))[i] =
                                repOf P cert feat ((cert.fn g).params[i]) := by
                              simp only [hgParamsEq, List.getElem_map]
                            rw [hEqRep]
                            exact FwdTargetOk.of_valOk hvok
                          have hdemS2a : DemandLe s2a.demand lp.demand :=
                            (coerceE_spec hco).1.demand.trans hdemS2
                          have hcovArgs : ArgsCovered vm loc0 as := scopeCovered_bind_rhs hSCov0
                          obtain ⟨_, dArgs, argWs, hm1, extA, evArgs, htvrsArgs⟩ :=
                            eval_tArgEs_complete fw hwf hdatas hvmCore
                              (by simp [beq_iff_eq.mp har]) henv0 hcovArgs htargetsCore hmap hdemS2a hvsEv htokArgs
                          obtain ⟨dCall, wCall, hm2, extC, evCall, htvrCall⟩ :=
                            hFunFwd k (Nat.le_refl k) g gd hfun hsz vs argWs hm1 v1 htvrsArgs hvsOk hcallRes hlim.1
                          have hv1Ok : ValOk cert dummyEnc (fsh.var x) v1 :=
                            hRetImp v1 (evalCall_valOk_fwd hchk hsz hvsOk hcallRes)
                          have hlimV1 : ValWithinLimit v1 := TVR_valWithinLimit hdatas hgRetCore htvrCall
                          have evCallExpr : EvalExprN world (max dArgs (dCall + 1)) [] loc0
                              (qualifyExprF F (callE (funName g) argEs)) h wCall hm2 := by
                            simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName,
                              Option.map_some, Aiur.Generic.Expr.map, List.map_map]
                            refine .call (Nat.lt_of_lt_of_le (Nat.lt_succ_self dCall) (Nat.le_max_right _ _))
                              (evArgs.mono (Nat.le_max_left _ _)) ?_
                            simpa [instanceName, Instance.symbol] using evCall
                          obtain ⟨dCo, w1, hm3, _, extCo, evCo, htvr1⟩ :=
                            eval_coerceE_complete fw hwf hdatas hco hdemS2 hgRetCore hrxCore
                              hlimV1 (FwdTargetOk.of_valOk hv1Ok) evCallExpr htvrCall
                          exact hStepBind dCo v1 w1 hm3 ((extA.trans extC).trans extCo) evCo htvr1 hv1Ok
                            (fun _ _ h0 => by cases h0) heval hlim.2
                    · have harf : (as.length == gd.params.length) = false := Bool.eq_false_iff.mpr har
                      simp only [harf, Bool.false_eq_true, ↓reduceIte] at hrhs
                      obtain ⟨_, _, h1, _⟩ := tBind_ok_inv hrhs
                      exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
                  · simp only [hsz, ↓reduceIte] at hrhs
                    obtain ⟨_, _, h1, _⟩ := tBind_ok_inv hrhs
                    exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
              · have hnotCall : ∀ g as, rhs ≠ .call g as := fun g as heq => hcall ⟨g, as, heq⟩
                rw [Fir.eval_bindRhs P k ρ J x rhs kCont hnotCall] at heval
                rw [FirEvalWithinLimit_bindRhs P k ρ J x rhs kCont hnotCall] at hlim
                cases hrEv : evalRhs P ρ rhs with
                | timeout | resource _ | trap | stuck => simp [hrEv, Sem.Result.bind] at heval
                | ok v1 =>
                  simp only [hrEv, Sem.Result.bind_ok] at heval
                  simp only [hrEv] at hlim
                  have hv1Ok : ValOk cert dummyEnc (fsh.var x) v1 :=
                    Fir.Proof.Shape.rhsSound hwf hEnvOk hrhsOk hrEv
                  obtain ⟨d1, w1, h1, ext1, evRhs, htvr1, hxOff⟩ :=
                    eval_tRhsE_noncall_complete fc fw hwf hkeys hdatas
                      (by cases rhs with
                          | prim op _ => simpa [codeNoWordPrims, Bool.not_eq_true'] using hnoW.1
                          | arg _ | ctor _ _ | proj _ _ _ | call _ _ => rfl)
                      hvmCore (namesBelow_of_allLocalLt hlocVm0) henv0 hnz hoffs0 hloaded0
                      (scopeCovered_bind_rhs hSCov0) hrxCore hrhs hdemS2 hrEv hlim.1
                      (FwdTargetOk.of_valOk hv1Ok)
                  exact hStepBind d1 v1 w1 h1 ext1 evRhs htvr1 hv1Ok hxOff heval hlim.2
            cases hpre : preloadProj? cx vm loaded x rhs kCont with
            | some znd =>
              rcases znd with ⟨z, nzNm, dZ⟩
              simp only [hpre] at hcode
              obtain ⟨_, hcode⟩ := tFreshLocal_step_inv_fwd hcode (fun _ => rfl)
              obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := tBind_ok_inv hcode
              obtain ⟨_, hcode⟩ := tFreshLocal_step_inv_fwd hcode (fun _ => rfl)
              obtain ⟨ke, s4, hk, hcode⟩ := tBind_ok_inv hcode
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
              obtain ⟨rfl, rfl⟩ := hcode
              obtain ⟨hlookZ, hptrZ⟩ := preloadProj?_some hpre
              have hcovZ : LocalsBound locals nzNm := by
                have hcovR := scopeCovered_bind_rhs hSCov
                unfold preloadProj? at hpre
                cases rhs with
                | proj z' _ _ =>
                  have hzEq : z' = z := by
                    dsimp only at hpre
                    split at hpre
                    · cases hl : vm.lookup z' with
                      | none => simp [hl] at hpre
                      | some p =>
                        rcases p with ⟨nm', r'⟩
                        cases r' <;> simp [hl] at hpre
                        exact hpre.2.1
                    · cases hpre
                  subst hzEq
                  exact hcovR nzNm (.data dZ) hlookZ
                | _ => simp at hpre
              obtain ⟨vz, wNode, hρz, hnodeZ, evLoad⟩ :=
                evalExprN_load_ptr_data_fwd (world := world) hlookZ hptrZ henv hcovZ
              have hle1Nl : st.nextLocal ≤ s1.nextLocal := hle1.nextLocal
              have hle1Succ : st.nextLocal ≤ s1.nextLocal + 1 := Nat.le_trans hle1Nl (Nat.le_succ _)
              have hfreshVm0 : localName s1.nextLocal ∉ vm.map fun p => p.2.1 :=
                (hlocVm.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshJ0 : localName s1.nextLocal ∉ jenv.flatMap fun je => je.capVars.map Prod.fst :=
                (hlocJ.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshOffs0 : localName s1.nextLocal ∉ offs.map fun p => p.2.1 :=
                (hlocOffs.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshLoaded0 : localName s1.nextLocal ∉ loaded.map fun p => p.2.1 :=
                (hlocLoaded.mono hle1Nl).not_mem (Nat.le_refl _)
              have hlocLocPre : AllLocalLt (s1.nextLocal + 1) (((localName s1.nextLocal, wNode) :: locals).map Prod.fst) := by
                intro s hs
                simp only [List.map_cons, List.mem_cons] at hs
                rcases hs with rfl | htl
                · exact ⟨s1.nextLocal, by omega, rfl⟩
                · exact hlocLocals.mono hle1Succ s htl
              obtain ⟨dInner, wOut, h', ext', evInner, htvrOut⟩ :=
                hBindCore { s1 with nextLocal := s1.nextLocal + 1 }
                  ((localName s1.nextLocal, wNode) :: locals)
                  ((z, (localName s1.nextLocal, dZ)) :: loaded.filter (·.1 != z))
                  re xOff? s2 s4 ke hrhs hk rfl (DemandLe.refl _)
                  (hlocVm.mono hle1Succ) (hlocJ.mono hle1Succ) (hlocOffs.mono hle1Succ)
                  (AllLocalLt_loaded_insert_fwd hlocLoaded (Nat.lt_succ_self _) hle1Succ)
                  hlocLocPre
                  (henv.cons_unused hfreshVm0) (scopeValsOk_cons_unused hfreshVm0 hfreshJ0 hSVals)
                  (scopeCovered_cons_unused hSCov) (hjenv.cons_unused hfreshJ0)
                  (hoffs.cons_unused hfreshOffs0)
                  (hloaded.insert hlookZ hptrZ hρz hnodeZ hfreshLoaded0)
              refine ⟨dInner, wOut, h', ext', ?_, htvrOut⟩
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map] at evInner ⊢
              exact mkF_let_bind (by simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad.mono (Nat.zero_le _)) evInner
            | none =>
              simp only [hpre] at hcode
              obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := tBind_ok_inv hcode
              obtain ⟨_, hcode⟩ := tFreshLocal_step_inv_fwd hcode (fun _ => rfl)
              obtain ⟨ke, s4, hk, hcode⟩ := tBind_ok_inv hcode
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
              obtain ⟨rfl, rfl⟩ := hcode
              exact hBindCore s1 locals loaded re xOff? s2 s4 ke hrhs hk rfl (DemandLe.refl _)
                (hlocVm.mono hle1.nextLocal) (hlocJ.mono hle1.nextLocal)
                (hlocOffs.mono hle1.nextLocal) (hlocLoaded.mono hle1.nextLocal)
                (hlocLocals.mono hle1.nextLocal) henv hSVals hSCov hjenv hoffs hloaded
        | jp j ps isRec body kCont =>
          cases hCodeOk with
          | jp hpsOk hbodyOk hkOk =>
            simp only [codeParamsNodup, codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hcpNd hnoW hcoreCode
            have hpsNodup : ps.Nodup := (Lower.allDistinct_iff_nodup ps).mp hcpNd.1.1
            have hpsCore : ∀ p ∈ ps, isNatCoreRep (repOf P cert feat (fsh.var p)) = true :=
              List.all_eq_true.mp hcoreCode.1.1
            unfold tCodeE at hcode
            obtain ⟨hle1, hcode⟩ := tFreshJp_step_inv_fwd hcode (fun _ => rfl)
            obtain ⟨s2, hle2, _, _, _, hcode⟩ := forIn_markRep_step_inv_fwd (g := Prod.snd) hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            obtain ⟨s3, hle3, _, _, hprObj, hcode⟩ := forIn_markRep_step_inv_fwd (g := id) hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            obtain ⟨s4, hle4, _, _, _, hcode⟩ := markRep_step_inv_fwd hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            obtain ⟨hle5, hcode⟩ := tFreshLocals_step_inv_fwd hcode (fun _ => rfl) (fun _ _ => rfl)
            obtain ⟨bodyExpr, s6, hbody, hcode⟩ := tBind_ok_inv hcode
            obtain ⟨hle7, hk⟩ := tEmitLifted_step_inv_fwd hcode (fun _ _ => rfl)
            have hCapSpec :
                ∀ (fCap : TVarMap → List TJEntry → List Var → JoinId → Bool → Code → Bool → List (String × Rep)),
                (∀ vm jenv ps j isRec body fc,
                  let caps := fCap vm jenv ps j isRec body fc
                  let initJmap := if isRec then (j, []) :: jenvMapOf jenv else jenvMapOf jenv
                  (caps.map Prod.fst).Nodup ∧
                  (∀ p ∈ caps, p ∈ (vm.map fun (q : Var × String × Rep) => q.2) ++ jenv.flatMap TJEntry.capVars) ∧
                  (fc = false → ∀ nm ∈ (vm.map fun q => q.2.1) ++ jenv.flatMap (fun je => je.capVars.map Prod.fst),
                    nm ∈ caps.map Prod.fst) ∧
                  (fc = true →
                    (∀ nm ∈ caps.map Prod.fst, nm ∈ freeCodeNames' vm ps initJmap body) ∧
                    (∀ nm ∈ freeCodeNames' vm ps initJmap body, nm ∈ caps.map Prod.fst))) →
                ∀ (fBV : TVarMap → List Var → List (String × Rep) → TVarMap),
                (∀ vm ps nrs, fBV vm ps nrs = bindTVm vm ps nrs) →
                let capVars := fCap vm jenv ps j isRec body cx.sched.filterJpCaptures
                let jpName := jpFunName fid st.nextJp
                let paramReps := ps.map fun p => cx.rep (fsh.var p)
                let pns := (List.range ps.length).map fun idx => localName (s4.nextLocal + idx)
                let ji : TJEntry := ⟨j, jpName, capVars, paramReps, retR⟩
                let bodyVm := fBV vm ps (pns.zip paramReps)
                let bodyJenv := if isRec then ji :: jenv else jenv
                let bodyNz := nz.filter fun v => !ps.contains v
                let bodyOffs : OffMap :=
                  (ps.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
                    match r with | .nat _ => some (p, (nm, 0)) | _ => none
                let liftedFn : Lower.Fn := {
                  name := jpName
                  params := capVars.map (fun (nm, r) => (nm, cx.aiurTy r)) ++
                    (pns.zip paramReps).map (fun (nm, r) => (nm, cx.aiurTy r))
                  result := cx.aiurTy retR
                  body := bodyExpr
                  isInline := shouldInlineJp cx.sched j isRec body kCont (cx.sched.forFun fid).splitFastpath
                }
                tCodeE cx fid fsh retR bodyVm bodyJenv bodyNz bodyOffs [] body
                  { s4 with nextLocal := s4.nextLocal + ps.length } = .ok (bodyExpr, s6) →
                tCodeE cx fid fsh retR vm (ji :: jenv) nz offs loaded kCont
                  { s6 with lifted := s6.lifted ++ [liftedFn] } = .ok (e, st') →
                ∃ d w h', Heap.Extends h h' ∧
                  EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
                  TVR P cert feat h' retR v w := by
              intro fCap hCap fBV hBV capVars jpName paramReps pns ji bodyVm bodyJenv bodyNz bodyOffs
                liftedFn hbody' hk'
              have hbodyVmEq : bodyVm = bindTVm vm ps (pns.zip paramReps) := hBV _ _ _
              obtain ⟨hcapNodup, hcapMem, hcapFalse, hcapTrue⟩ := hCap vm jenv ps j isRec body cx.sched.filterJpCaptures
              have hlePre : TStateLe st s4 := ((hle1.trans hle2).trans hle3).trans hle4
              have hle6 := (tCodeE_spec hbody').1
              have hle8 := (tCodeE_spec hk').1
              have hdem6 : DemandLe s6.demand lp.demand := (hle7.demand.trans hle8.demand).trans hdemLp
              have hdemS3Lp : DemandLe s3.demand lp.demand :=
                ((hle4.demand.trans hle5.demand).trans hle6.demand).trans hdem6
              have hparamObjR : ∀ r ∈ paramReps, r = .obj → lp.demand.needObj = true :=
                fun r hr hobj => hdemS3Lp.needObj (hprObj r hr hobj)
              have hparamValidData : ∀ r ∈ paramReps, ∀ did, r = .data did → validData P cert did = true := by
                intro r hr did hEq
                obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
                exact repOf_eq_data_valid_fwd hEq
              have hlocCap : AllLocalLt st.nextLocal (capVars.map Prod.fst) := by
                intro s hs
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
                rcases List.mem_append.mp (hcapMem p hp) with h1 | h2
                · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp h1
                  exact hlocVm _ (List.mem_map.mpr ⟨q, hq, congrArg Prod.fst hqEq⟩)
                · obtain ⟨je, hje, hpe⟩ := List.mem_flatMap.mp h2
                  exact hlocJ _ (List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨p, hpe, rfl⟩⟩)
              have hcapValOk : ∀ q ∈ capVars, LocalValOk P cert feat enums locals q.1 q.2 := by
                intro q hq
                rcases List.mem_append.mp (hcapMem q hq) with h1 | h2
                · obtain ⟨p, hp, hpEq⟩ := List.mem_map.mp h1
                  rw [← hpEq]; exact hSVals.1 p hp
                · obtain ⟨je, hje, hqe⟩ := List.mem_flatMap.mp h2
                  exact hSVals.2 je hje q hqe
              have hpnsLen : ps.length = pns.length := by simp [pns]
              have hpnsNodup : pns.Nodup :=
                List.Nodup.map (fun _ _ heq => by have := localName_inj heq; omega) List.nodup_range
              have hpnsLt : AllLocalLt (s4.nextLocal + ps.length) pns := by
                intro s hs
                simp only [pns, List.mem_map, List.mem_range] at hs
                obtain ⟨idx, hidx, rfl⟩ := hs
                exact ⟨s4.nextLocal + idx, by omega, rfl⟩
              have hpnsNotInCap : ∀ p ∈ pns, p ∉ capVars.map Prod.fst := by
                intro p hp hmem
                simp only [pns, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocCap.mono hlePre.nextLocal).not_mem (by omega) hmem
              have hpnsNotInVm : ∀ p ∈ pns, p ∉ vm.map fun q => q.2.1 := by
                intro p hp hmem
                simp only [pns, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocVm.mono hlePre.nextLocal).not_mem (by omega) hmem
              have hpnsNotInJ : ∀ p ∈ pns, p ∉ jenv.flatMap fun je => je.capVars.map Prod.fst := by
                intro p hp hmem
                simp only [pns, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocJ.mono hlePre.nextLocal).not_mem (by omega) hmem
              have hwfLiftedBody : ∀ g ∈ s6.lifted,
                  isCleanNoU32 g.body = true ∧
                  WorldProvidesFnWellFormed enums world (qualified g.name)
                    (g.params.map fun (nm, ty) => (nm, tyToCore ty))
                    (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                fun g hg => hLifted g (hle8.lifted g (List.mem_append_left _ hg))
              have hwfJpRaw := hLifted liftedFn (hle8.lifted liftedFn (List.mem_append_right _ List.mem_cons_self))
              have hbodyClean : isCleanNoU32 bodyExpr = true := hwfJpRaw.1
              have hparamRepsCore : ∀ pr ∈ paramReps, isNatCoreRep pr = true := by
                intro pr hpr; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr; exact hpsCore p hp
              have hbodyVmCore : TVarMapNatCore bodyVm := by
                rw [hbodyVmEq]
                intro y ny ry hl
                rcases lookup_bindTVm_inv hpnsLen (by simp [pns, paramReps]) hl with ⟨_, hny⟩ | ⟨_, hl'⟩
                · rcases bindTVm_mem_fwd (mem_of_lookup_eq_some_fwd hl) with h1 | ⟨_, _, nr, hnr, hEq⟩
                  · exact False.elim (hpnsNotInVm ny hny (List.mem_map.mpr ⟨(y, (ny, ry)), h1, rfl⟩))
                  · obtain ⟨_, hnrEq⟩ := Prod.mk.inj hEq
                    have hrEq : ry = nr.2 := congrArg Prod.snd hnrEq
                    rw [hrEq]
                    exact hparamRepsCore nr.2 (List.of_mem_zip hnr).2
                · exact hvmCore y ny ry hl'
              have hjCoreCons : ∀ ji' ∈ (ji :: jenv), ∀ pr ∈ ji'.paramReps, isNatCoreRep pr = true := by
                intro ji' hji'
                rcases List.mem_cons.mp hji' with rfl | htl
                · exact hparamRepsCore
                · exact hjCore ji' htl
              have hjCoreBody : ∀ ji' ∈ bodyJenv, ∀ pr ∈ ji'.paramReps, isNatCoreRep pr = true := by
                dsimp only [bodyJenv]; cases isRec <;> first | exact hjCore | exact hjCoreCons
              have hlePreNl : st.nextLocal ≤ s4.nextLocal := hlePre.nextLocal
              have hlocVmBody : AllLocalLt (s4.nextLocal + ps.length) (bodyVm.map fun p => p.2.1) := by
                rw [hbodyVmEq]
                apply AllLocalLt_bindTVm_fwd hlocVm _ (by omega)
                intro s hs; obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs; exact hpnsLt _ (List.of_mem_zip hnr).1
              have hlocJBody : AllLocalLt (s4.nextLocal + ps.length)
                  (bodyJenv.flatMap fun je => je.capVars.map Prod.fst) := by
                dsimp only [bodyJenv]
                cases isRec with
                | false => exact hlocJ.mono (by omega)
                | true =>
                  intro s hs
                  rcases List.mem_append.mp hs with h1 | h2
                  · exact hlocCap.mono (by omega) s h1
                  · exact hlocJ.mono (by omega) s h2
              have hlocOffsBody : AllLocalLt (s4.nextLocal + ps.length) (bodyOffs.map fun p => p.2.1) :=
                AllLocalLt_initOffs_fwd hpnsLt
              set je : Fir.JEntry := { id := j, charged := false, env := ρ, params := ps, body := body, isRec := isRec }
              -- Inner strong induction on `k1 ≤ k` for `jiComplete` (supports recursive join points).
              have jiComplete : ∀ k1, k1 ≤ k →
                  ∀ h1, Heap.Extends h h1 →
                  ∀ capWs vs ws v1,
                    EvalCapArgs locals (ji.capVars.map Prod.fst) capWs →
                    TVRs P cert feat h1 ji.paramReps vs ws →
                    ValsOk cert dummyEnc (fsh.join j) vs →
                    Fir.eval P k1 (Fir.bindAll ρ ps vs) (je.after J) body = .ok v1 →
                    FirEvalWithinLimit P k1 (Fir.bindAll ρ ps vs) (je.after J) body →
                    ∃ d w h2, Heap.Extends h1 h2 ∧
                      EvalFnN world d (qualified ji.fnName) (capWs ++ ws) h1 w h2 ∧
                      TVR P cert feat h2 (repOf P cert feat fsh.ret) v1 w := by
                intro k1
                induction k1 using Nat.strongRecOn with
                | _ k1 ihK1 =>
                  intro hk1Le h1 ext1 capWs vs ws v1 hcapDef htvrs hvsOk hevB hlimB
                  have hcapLen : capWs.length = (capVars.map Prod.fst).length := hcapDef.length_eq
                  have hwsLen : ws.length = pns.length := by
                    have := htvrs.length_eq
                    simp only [ji, paramReps, List.length_map] at this
                    simp [pns, this]
                  have henvCap : TEnvRel P cert feat h1 fsh vm ρ ((capVars.map Prod.fst).zip capWs) :=
                    (henv.extend ext1).of_capZip hcapNodup hcapDef
                  have hpnsDisjBase : ∀ p ∈ pns, p ∉ ((capVars.map Prod.fst).zip capWs).map Prod.fst := by
                    intro p hp hmem
                    rw [List.map_fst_zip (by omega)] at hmem
                    exact hpnsNotInCap p hp hmem
                  have henvBody : TEnvRel P cert feat h1 fsh bodyVm (Fir.bindAll ρ ps vs)
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) := by
                    rw [hbodyVmEq]
                    exact TEnvRel.bindTVm_append hpnsLen hpnsNodup hpnsDisjBase hpnsNotInVm henvCap htvrs
                  have hdisjJExtra : ∀ p ∈ pns.zip ws,
                      p.1 ∉ jenv.flatMap fun je => je.capVars.map Prod.fst :=
                    fun p hp => hpnsNotInJ p.1 (List.of_mem_zip hp).1
                  have hjenvBase : TJEnvFwdRel P cert feat enums world k1 h1 fsh jenv J
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) :=
                    (((hjenv.extend ext1).mono_clock hk1Le).of_capZip hcapNodup hcapDef).append_right hdisjJExtra
                  have hjenvBody : TJEnvFwdRel P cert feat enums world k1 h1 fsh bodyJenv (je.after J)
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) := by
                    dsimp only [bodyJenv]
                    cases hrec : isRec with
                    | false => simpa [je, Fir.JEntry.after, hrec] using hjenvBase
                    | true =>
                      simp only [je, Fir.JEntry.after, hrec, ↓reduceIte]
                      have hcaRec : CapAgree (ji.capVars.map Prod.fst) locals
                          ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) :=
                        ((CapAgree.refl (capVars.map Prod.fst) locals).of_capZip hcapNodup hcapDef).append_right
                          (fun p hp => hpnsNotInCap p.1 (List.of_mem_zip hp).1)
                      refine .cons rfl (qualifyName_jpFunName fid st.nextJp) hpsOk rfl hretEq hcaRec ?_ hjenvBase
                      intro k2 hk2Lt h1' ext1' capWs' vs' ws' v1' hcapDef' htvrs' hvsOk' hevRec hlimRec
                      have hres := ihK1 k2 hk2Lt (Nat.le_trans (Nat.le_of_lt hk2Lt) hk1Le)
                        h1' (ext1.trans ext1') capWs' vs' ws' v1' hcapDef' htvrs' hvsOk'
                        (by simpa [je, Fir.JEntry.after, hrec] using hevRec)
                        (by simpa [je, Fir.JEntry.after, hrec] using hlimRec)
                      exact hres
                  have hEnvOkBody : EnvOk cert dummyEnc fsh (Fir.bindAll ρ ps vs) :=
                    Fir.Proof.Shape.envOk_bindAll ps (fsh.join j) vs ρ hEnvOk hpsOk hvsOk
                  have hnzBody : NzRel (Fir.bindAll ρ ps vs) bodyNz := hnz.filter_bindAll ps vs
                  have hoffsBody : OffsFwdRel (Fir.bindAll ρ ps vs)
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) bodyOffs :=
                    OffsFwdRel.of_initOffs hpsNodup hpnsLen hpnsNodup hpnsDisjBase htvrs
                  have hlocLocBody : AllLocalLt (s4.nextLocal + ps.length)
                      (((capVars.map Prod.fst).zip capWs ++ pns.zip ws).map Prod.fst) := by
                    rw [List.map_append, List.map_fst_zip (by omega), List.map_fst_zip (by omega)]
                    intro s hs
                    rcases List.mem_append.mp hs with h1' | h2'
                    · exact hlocCap.mono (by omega) s h1'
                    · exact hpnsLt s h2'
                  have hSValsBody : ScopeValsOk P cert feat enums bodyVm bodyJenv
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) := by
                    have hcapFstMap : ((capVars.map Prod.fst).zip capWs).map Prod.fst = capVars.map Prod.fst :=
                      List.map_fst_zip (by omega)
                    have hpnsFstMap : (pns.zip ws).map Prod.fst = pns := List.map_fst_zip (by omega)
                    constructor
                    · intro p hp
                      rw [hbodyVmEq] at hp
                      rcases bindTVm_mem_fwd hp with hvmM | ⟨_, _, nr, hnr, rfl⟩
                      · exact localValOk_of_capZip_append hcapNodup hcapDef
                          (by rw [hpnsFstMap]; intro hmem; exact hpnsNotInVm p.2.1 hmem (List.mem_map.mpr ⟨p, hvmM, rfl⟩))
                          (hSVals.1 p hvmM)
                      · intro w' hfind
                        have hpnMem : nr.1 ∈ pns := (List.of_mem_zip hnr).1
                        have hright := find?_zip_append_right_of_not_mem
                          (by rw [hcapFstMap]; exact hpnsNotInCap nr.1 hpnMem) hfind
                        exact localValOk_zip_pns fw.enumsOk hdataObj (by simp [pns, paramReps]) hpnsNodup
                          hparamObjR hparamValidData htvrs nr hnr w' hright
                    · intro je' hje' q hq
                      have hqOk : LocalValOk P cert feat enums locals q.1 q.2 := by
                        dsimp only [bodyJenv] at hje'
                        cases isRec with
                        | false => exact hSVals.2 je' hje' q hq
                        | true =>
                          rcases List.mem_cons.mp hje' with rfl | htl
                          · exact hcapValOk q hq
                          · exact hSVals.2 je' htl q hq
                      have hqNi : q.1 ∉ (pns.zip ws).map Prod.fst := by
                        rw [hpnsFstMap]; intro hmem
                        dsimp only [bodyJenv] at hje'
                        cases isRec with
                        | false => exact hpnsNotInJ q.1 hmem (List.mem_flatMap.mpr ⟨je', hje', List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
                        | true =>
                          rcases List.mem_cons.mp hje' with rfl | htl
                          · exact hpnsNotInCap q.1 hmem (List.mem_map.mpr ⟨q, hq, rfl⟩)
                          · exact hpnsNotInJ q.1 hmem (List.mem_flatMap.mpr ⟨je', htl, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
                      exact localValOk_of_capZip_append hcapNodup hcapDef hqNi hqOk
                  have hSCovBody : ScopeCovered sched.filterJpCaptures bodyVm bodyJenv
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) body := by
                    rw [hbodyVmEq]
                    exact scopeCovered_jp_body rfl hcapLen.symm hpnsLen (by simp [pns, paramReps]) hwsLen.symm
                      hcapFalse (fun htr => (hcapTrue htr).2)
                  -- Invoke outer IH: either `k1 < k` (use `ihK`) or `k1 = k` (use `ihM`).
                  have hBodyRes : ∃ dB wB h2, Heap.Extends h1 h2 ∧
                      EvalExprN world dB [] ((capVars.map Prod.fst).zip capWs ++ pns.zip ws)
                        (qualifyExprF F bodyExpr) h1 wB h2 ∧
                      TVR P cert feat h2 retR v1 wB := by
                    by_cases hkLt : k1 < k
                    · exact ihK k1 hkLt fid fsh retR bodyVm bodyJenv bodyNz bodyOffs [] body _ s6 bodyExpr
                        (Fir.bindAll ρ ps vs) (je.after J)
                        ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) h1 v1
                        hretEq hretCore hbodyOk hcpNd.1.2 hnoW.1 hcoreCode.1.2 (codeNarrowFree_jp hnf).1 hbodyVmCore hjCoreBody
                        hbody' hdem6 hlocVmBody hlocJBody hlocOffsBody (fun _ hm => by simp at hm)
                        hlocLocBody hwfLiftedBody hEnvOkBody henvBody hSValsBody hSCovBody hjenvBody
                        hnzBody hoffsBody .nil hevB hlimB
                    · have hkEq : k1 = k := Nat.le_antisymm hk1Le (Nat.not_lt.mp hkLt)
                      subst hkEq
                      have hbodyMeas : body.size + Fir.jweight (je.after J) < m := by
                        rw [Fir.JEntry.jweight_after, ← hmeas]
                        simp only [Code.size]
                        omega
                      exact ihM (body.size + Fir.jweight (je.after J)) hbodyMeas body (je.after J) rfl
                        fid fsh retR bodyVm bodyJenv bodyNz bodyOffs [] _ s6 bodyExpr
                        (Fir.bindAll ρ ps vs)
                        ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) h1 v1
                        hretEq hretCore hbodyOk hcpNd.1.2 hnoW.1 hcoreCode.1.2 (codeNarrowFree_jp hnf).1 hbodyVmCore hjCoreBody
                        hbody' hdem6 hlocVmBody hlocJBody hlocOffsBody (fun _ hm => by simp at hm)
                        hlocLocBody hwfLiftedBody hEnvOkBody henvBody hSValsBody hSCovBody hjenvBody
                        hnzBody hoffsBody .nil hevB hlimB
                  obtain ⟨dB, wB, h2, ext2, evBody, htvrB⟩ := hBodyRes
                  have evBodyR := evalExprN_to_rewriteExpr_clean hbodyClean evBody
                  -- Prepare `liftedFn` via `WorldProvidesFnWellFormed` on `capWs ++ ws`.
                  obtain ⟨hcapTys, hcapWf⟩ := evalCapArgs_types_wellFormed hcapValOk hcapDef
                  have hwsTys : ws.map Value.type = paramReps.map (repCoreTy P cert feat) :=
                    TVRs_types_eq htvrs
                  have hwsWf : (ws.map (Generic.wellFormed enums)).all id = true :=
                    TVRs_wellFormed fw.enumsOk hdataObj hparamObjR hparamValidData htvrs
                  have hAllTys : (capWs ++ ws).map Value.type =
                      (liftedFn.params.map fun (nm, ty) => (nm, tyToCore ty)).map Prod.snd := by
                    simp only [liftedFn, List.map_append, List.map_map, hcapTys, hwsTys]
                    congr 1
                    · simp only [cx, TCx.aiurTy, Function.comp_def, tyToCore_aiurTyOf]
                    · have hlenZ : pns.length = paramReps.length := by simp [pns, paramReps]
                      have hsnd : (pns.zip paramReps).map Prod.snd = paramReps := List.map_snd_zip (Nat.le_of_eq hlenZ.symm)
                      conv_lhs => rw [← hsnd]
                      rw [List.map_map]
                      simp only [cx, TCx.aiurTy, Function.comp_def, tyToCore_aiurTyOf]
                  have hAllWf : ((capWs ++ ws).map (Generic.wellFormed enums)).all id = true := by
                    simp [List.map_append, List.all_append, hcapWf, hwsWf]
                  have hprep := hwfJpRaw.2 (capWs ++ ws) hAllTys hAllWf
                  have hliftedFst : (liftedFn.params.map fun (nm, ty) => (nm, tyToCore ty)).map Prod.fst =
                      capVars.map Prod.fst ++ pns := by
                    simp only [liftedFn, List.map_append, List.map_map]
                    congr 1
                    have hlenZ : pns.length = paramReps.length := by simp [pns, paramReps]
                    change (pns.zip paramReps).map Prod.fst = pns
                    exact List.map_fst_zip (Nat.le_of_eq hlenZ)
                  rw [hliftedFst, List.zip_append (by omega)] at hprep
                  exact ⟨dB, wB, h2, ext2, .intro hprep evBodyR, hretEq ▸ htvrB⟩
              -- Step into continuation `kCont` with `ji :: jenv` and `je :: J`.
              have hst6Ge : st.nextLocal ≤ s6.nextLocal :=
                Nat.le_trans (Nat.le_trans hlePre.nextLocal (Nat.le_add_right _ _)) hle6.nextLocal
              have hlocJK : AllLocalLt s6.nextLocal ((ji :: jenv).flatMap fun je => je.capVars.map Prod.fst) := by
                intro s hs
                simp only [List.flatMap_cons, List.mem_append] at hs
                rcases hs with h1 | h2
                · exact hlocCap.mono hst6Ge s h1
                · exact hlocJ.mono hst6Ge s h2
              have hSValsK : ScopeValsOk P cert feat enums vm (ji :: jenv) locals := by
                refine ⟨hSVals.1, fun je' hje' q hq => ?_⟩
                rcases List.mem_cons.mp hje' with rfl | htl
                · exact hcapValOk q hq
                · exact hSVals.2 je' htl q hq
              have hSCovK : ScopeCovered sched.filterJpCaptures vm (ji :: jenv) locals kCont :=
                scopeCovered_jp_cont rfl hcapMem (fun htr => (hcapTrue htr).1) hSCov
              have hjenvK : TJEnvFwdRel P cert feat enums world k h fsh (ji :: jenv) (je :: J) locals :=
                .cons rfl (qualifyName_jpFunName fid st.nextJp) hpsOk rfl hretEq
                  (CapAgree.refl _ locals) jiComplete hjenv
              have hkContMeas : kCont.size + Fir.jweight (je :: J) < m := by
                rw [← hmeas]
                simp [Code.size, Fir.jweight, je, Fir.JEntry.weight]
                omega
              rw [Fir.eval_jp] at heval
              rw [FirEvalWithinLimit_jp] at hlim
              exact ihM (kCont.size + Fir.jweight (je :: J)) hkContMeas kCont (je :: J) rfl
                fid fsh retR vm (ji :: jenv) nz offs loaded _ st' e ρ locals h v
                hretEq hretCore hkOk hcpNd.2 hnoW.2 hcoreCode.2 (codeNarrowFree_jp hnf).2 hvmCore hjCoreCons
                hk' hdemLp (hlocVm.mono hst6Ge) hlocJK (hlocOffs.mono hst6Ge)
                (hlocLoaded.mono hst6Ge) (hlocLocals.mono hst6Ge) hLifted hEnvOk henv
                hSValsK hSCovK hjenvK hnz hoffs hloaded heval hlim
            exact hCapSpec _
              (collectJpCaptures_fwd_poly _ _
                (fun _ _ _ _ _ _ _ => rfl)
                (freeCodeNames_eq_poly _ _ _ _ _ _ _ _
                  (fun _ _ _ _ => rfl)
                  (fun _ _ _ _ c => by cases c <;> rfl)
                  (fun _ _ _ _ alts => by cases alts with | nil => rfl | cons a _ => cases a; rfl)
                  (fun _ _ _ _ d => by cases d <;> rfl)
                  (fun _ _ => rfl)
                  (fun _ _ r => by cases r <;> rfl)
                  (fun _ _ _ => rfl)
                  (fun _ _ a => by cases a <;> rfl)))
              _ (bindTVm_poly_fwd _ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
              hbody hk
        | jmp j as =>
          cases hCodeOk with
          | jmp hArgsOk =>
            unfold tCodeE at hcode
            cases hf : jenv.find? (·.id == j) with
            | none => simp only [hf] at hcode; exact False.elim (tLift_throw_elim hcode (fun _ _ => rfl))
            | some ji =>
              simp only [hf] at hcode
              by_cases har : (as.length == ji.paramReps.length) = true
              · simp only [har, ↓reduceIte] at hcode
                obtain ⟨argEs, s1, hmap, hcode⟩ := tBind_ok_inv hcode
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
                obtain ⟨rfl, rfl⟩ := hcode
                obtain ⟨je, Jrest, localsDef, hlookJ, hqual, hParamsOk, hRepsEq, hCapAgree, hJComp⟩ :=
                  hjenv.find_lookup hf
                have hJoinEq : fsh.join j = je.params.map fsh.var := paramsOk_eq_map_fwd hParamsOk
                have hRepsMap : ji.paramReps = (fsh.join j).map fun σ => repOf P cert feat σ := by
                  rw [hRepsEq, hJoinEq, List.map_map]; rfl
                rw [Fir.eval_jmp, hlookJ] at heval
                rw [FirEvalWithinLimit_jmp] at hlim
                simp only [hlookJ] at hlim
                cases hvsEv : evalArgs ρ as with
                | none => simp [hvsEv, Sem.Result.ofOption, Sem.Result.bind] at heval
                | some vs =>
                  simp only [hvsEv, Sem.Result.ofOption, Sem.Result.bind_ok, Fir.jumpTo] at heval
                  simp only [hvsEv] at hlim
                  by_cases hlenV : vs.length = je.params.length
                  · simp only [hlenV, ↓reduceIte] at heval hlim
                    obtain ⟨hcovArgs, hcovCaps⟩ := scopeCovered_jmp hf hSCov
                    obtain ⟨capWs, hcapCur, evCaps⟩ := evalCapArgs_of_localsBound (world := world) (h := h) _ hcovCaps
                    have hcapDef : EvalCapArgs localsDef (ji.capVars.map Prod.fst) capWs :=
                      evalCapArgs_of_capAgree_fwd hCapAgree hcapCur
                    have hvsOk : ValsOk cert dummyEnc (fsh.join j) vs :=
                      Fir.Proof.Shape.argsSound hEnvOk as (fsh.join j) vs hArgsOk hvsEv
                    have hjiCore : ∀ r ∈ ji.paramReps, isNatCoreRep r = true :=
                      hjCore ji (List.mem_of_find?_eq_some hf)
                    have htokArgs : ∀ i (hi : i < ji.paramReps.length) (hvi : i < vs.length),
                        FwdTargetOk P cert feat ji.paramReps[i] vs[i] := by
                      intro i hi hvi
                      have hσLen : i < (fsh.join j).length := by
                        rw [hRepsMap, List.length_map] at hi; exact hi
                      have hvok := Fir.Proof.Shape.valsOk_get _ _ hvsOk i _ _
                        (List.getElem?_eq_getElem hσLen) (List.getElem?_eq_getElem hvi)
                      have hEqR : ji.paramReps[i] = repOf P cert feat ((fsh.join j)[i]) := by
                        simp only [hRepsMap, List.getElem_map]
                      rw [hEqR]; exact FwdTargetOk.of_valOk hvok
                    obtain ⟨_, dArgs, argWs, hm1, ext1, evArgs, htvrsArgs⟩ :=
                      eval_tArgEs_complete fw hwf hdatas hvmCore (beq_iff_eq.mp har) henv hcovArgs
                        hjiCore hmap hdemLp hvsEv htokArgs
                    have hCallRes : ∃ dFn wOut h2, Heap.Extends hm1 h2 ∧
                        EvalFnN world dFn (qualified ji.fnName) (capWs ++ argWs) hm1 wOut h2 ∧
                        TVR P cert feat h2 (repOf P cert feat fsh.ret) v wOut := by
                      cases hch : je.charged with
                      | false =>
                        simp only [hch, Bool.false_eq_true, ↓reduceIte] at heval hlim
                        exact hJComp k (by simp [hch]) hm1 ext1 capWs vs argWs v hcapDef htvrsArgs hvsOk heval hlim
                      | true =>
                        simp only [hch, ↓reduceIte] at heval hlim
                        cases k with
                        | zero => simp [Sem.later] at heval
                        | succ kPred =>
                          simp only [Sem.later] at heval
                          exact hJComp kPred (by simp [hch]) hm1 ext1 capWs vs argWs v hcapDef htvrsArgs hvsOk heval hlim
                    obtain ⟨dFn, wOut, h2, ext2, evFn, htvrOut⟩ := hCallRes
                    have hcapMap : (ji.capVars.map fun (p : String × Rep) => vE p.1).map (qualifyExprF F) =
                        (ji.capVars.map Prod.fst).map fun nm => qualifyExprF F (vE nm) := by
                      simp only [List.map_map]; rfl
                    have evAllArgs : EvalArgsN world (max dArgs (dFn + 1)) [] locals
                        ((ji.capVars.map (fun (p : String × Rep) => vE p.1) ++ argEs).map (qualifyExprF F))
                        h (capWs ++ argWs) hm1 := by
                      rw [List.map_append, hcapMap]
                      exact evalArgsN_append_fwd (evCaps.mono (Nat.zero_le _)) (evArgs.mono (Nat.le_max_left _ _))
                    refine ⟨max dArgs (dFn + 1), wOut, h2, ext1.trans ext2, ?_, hretEq.symm ▸ htvrOut⟩
                    simp only [callE, qualifyExprF, qualifyExpr, hqual, Option.map_some,
                      Aiur.Generic.Expr.map]
                    rw [map_qualifyExprF_fwd]
                    exact .call (Nat.lt_of_lt_of_le (Nat.lt_succ_self dFn) (Nat.le_max_right _ _))
                      evAllArgs (by simpa [instanceName, Instance.symbol] using evFn)
                  · simp [hlenV] at heval
              · have harf : (as.length == ji.paramReps.length) = false := Bool.eq_false_iff.mpr har
                simp only [harf, Bool.false_eq_true, ↓reduceIte] at hcode
                obtain ⟨_, _, h1, _⟩ := tBind_ok_inv hcode
                exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
        | case x alts dOpt =>
          cases hCodeOk with
          | case hAltsOk hOptOk =>
            simp only [codeParamsNodup, codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hcpNd hnoW hcoreCode
            unfold tCodeE at hcode
            cases hlook : vm.lookup x with
            | none => simp only [hlook] at hcode; exact False.elim (tLift_throw_elim hcode (fun _ _ => rfl))
            | some nr =>
              rcases nr with ⟨nx, rx⟩
              simp only [hlook] at hcode
              have hrxCore : isNatCoreRep rx = true := hvmCore x nx rx hlook
              rw [Fir.eval_case] at heval
              rw [FirEvalWithinLimit_case] at hlim
              have hCaseCore :
                  ∀ (scrutNm : String) (ld0 : LoadedMap) (s0 s1 s2 : TState)
                    (altEs : List (CtorKey × Lower.Expr)) (dE : Option Lower.Expr) (ce : Lower.Expr)
                    (loc0 : Environment F Nat) (wx : SourceValue F) (vx : Fir.Val),
                    tAltsE cx fid fsh retR vm jenv nz offs ld0 x rx alts s0 = .ok (altEs, s1) →
                    tOptE cx fid fsh retR vm jenv nz offs ld0 dOpt s1 = .ok (dE, s2) →
                    tCaseE cx scrutNm rx retR altEs dE s2 = .ok (ce, st') →
                    ρ.get? x = some vx →
                    loc0.find? (·.1 == scrutNm) = some (scrutNm, wx) →
                    TVRScrut P cert feat h rx vx wx →
                    AllLocalLt s0.nextLocal (vm.map fun p => p.2.1) →
                    AllLocalLt s0.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
                    AllLocalLt s0.nextLocal (offs.map fun p => p.2.1) →
                    AllLocalLt s0.nextLocal (ld0.map fun p => p.2.1) →
                    AllLocalLt s0.nextLocal (loc0.map Prod.fst) →
                    TEnvRel P cert feat h fsh vm ρ loc0 →
                    ScopeValsOk P cert feat enums vm jenv loc0 →
                    ScopeCovered sched.filterJpCaptures vm jenv loc0 (.case x alts dOpt) →
                    TJEnvFwdRel P cert feat enums world k h fsh jenv J loc0 →
                    OffsFwdRel ρ loc0 offs →
                    LoadedRel P cert feat h ρ vm loc0 ld0 →
                    ∃ d w h', Heap.Extends h h' ∧
                      EvalExprN world d [] loc0 (qualifyExprF F ce) h w h' ∧
                      TVR P cert feat h' retR v w := by
                intro scrutNm ld0 s0 s1 s2 altEs dE ce loc0 wx vx
                  halts hdOpt hcase hρx hlocx htvrX
                  hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 hlocLoc0 henv0 hSVals0 hSCov0 hjenv0 hoffs0 hloaded0
                simp only [hρx, Sem.Result.ofOption, Sem.Result.bind_ok] at heval hlim
                cases hasCtor : vx.asCtor P.known with
                | none => simp [hasCtor] at heval
                | some ckfs =>
                  rcases ckfs with ⟨ck, scrutFs⟩
                  simp only [hasCtor] at heval hlim
                  have hleAlts := (tAltsE_spec halts).1
                  have hleOpt := (tOptE_spec hdOpt).1
                  have hleCase := (tCaseE_spec hcase).1
                  have hdemS2 : DemandLe s2.demand lp.demand := hleCase.demand.trans hdemLp
                  have hdemS1 : DemandLe s1.demand lp.demand := hleOpt.demand.trans hdemS2
                  have hlifS2 : ∀ g ∈ s2.lifted,
                      isCleanNoU32 g.body = true ∧
                      WorldProvidesFnWellFormed enums world (qualified g.name)
                        (g.params.map fun (nm, ty) => (nm, tyToCore ty))
                        (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                    fun g hg => hLifted g (hleCase.lifted ▸ hg)
                  have hlifS1 : ∀ g ∈ s1.lifted,
                      isCleanNoU32 g.body = true ∧
                      WorldProvidesFnWellFormed enums world (qualified g.name)
                        (g.params.map fun (nm, ty) => (nm, tyToCore ty))
                        (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                    fun g hg => hlifS2 g (hleOpt.lifted g hg)
                  obtain ⟨hSome, hNone⟩ := tAltsE_find_fwd (k := ck) halts
                  have hRunSelected : ∀ (selectedE : Lower.Expr) (dBody : Nat) (wOut : SourceValue F) (h' : Heap F),
                      ((altEs.find? (·.1 == ck) = some (ck, selectedE)) ∨
                       (altEs.find? (·.1 == ck) = none ∧ dE = some selectedE)) →
                      EvalExprN world dBody [] loc0 (qualifyExprF F selectedE) h wOut h' →
                      EvalExprN world dBody [] loc0 (qualifyExprF F ce) h wOut h' := by
                    intro selectedE dBody wOut h' hSel evSel
                    apply eval_tCaseE_complete fc hkeys hrxCore hlocx htvrX hasCtor hcase hSel
                    intro extra hExtra
                    apply evalExprN_prepend_disjoint (fun p hp hmem => ?_) evSel
                    obtain ⟨idx, hidxGe, hpEq⟩ := hExtra p hp
                    have hs0LeS2 : s0.nextLocal ≤ s2.nextLocal := (hleAlts.trans hleOpt).nextLocal
                    exact (hlocLoc0.mono (Nat.le_trans hs0LeS2 hidxGe)).not_mem (Nat.le_refl _) (hpEq ▸ hmem)
                  cases hfind : altEs.find? (·.1 == ck) with
                  | some p =>
                    have hp1 : p.1 = ck := beq_iff_eq.mp (by simpa using List.find?_some hfind)
                    have hfind' : altEs.find? (·.1 == ck) = some (ck, p.2) := by
                      cases p; simp only at hp1; subst hp1; exact hfind
                    obtain ⟨b, stA, stB, hbMem, hbSz, hbCode, hleA, hlifB, hdemB, hbOk, hbNf, hbNd, hbNoW, hbCore, hevAlts, hlimAlts⟩ :=
                      hSome (ck, p.2) hfind'
                    rw [hevAlts] at heval
                    rw [hlimAlts] at hlim
                    have hnzB : NzRel ρ (if rx.isFieldNat && P.known.natSucc == some ck then
                        if nz.contains x then nz else x :: nz else nz) := by
                      by_cases hcond : (rx.isFieldNat && P.known.natSucc == some ck) = true
                      · simp only [hcond, ↓reduceIte]
                        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                        obtain ⟨hfnat, hks⟩ := hcond
                        have hpos : ∃ n, vx = .lit (.nat n) ∧ 0 < n := by
                          cases rx with
                          | nat _ | w8 | w16 =>
                            cases htvrX
                            rename_i n0 _
                            cases n0 with
                            | zero =>
                              simp only [Fir.Val.asCtor] at hasCtor
                              cases hkz : P.known.natZero with
                              | none => simp [hkz] at hasCtor
                              | some kz =>
                                simp only [hkz] at hasCtor; cases hasCtor
                                have hnp := coreProgram_natPinsDistinct hcore
                                simp [natPinsDistinct, hkz, hks] at hnp
                            | succ m0 => exact ⟨m0 + 1, rfl, Nat.succ_pos m0⟩
                          | irr | w32 | w64 | «enum» _ | data _ | obj =>
                            simp [Rep.isFieldNat] at hfnat
                        obtain ⟨n0, rfl, hn0Pos⟩ := hpos
                        split
                        · exact hnz
                        · exact hnz.cons hρx hn0Pos
                      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hnz
                    have hbMeas : b.size + Fir.jweight J < m := by
                      rw [← hmeas]; simp only [Code.size]; omega
                    obtain ⟨dB, wB, h', ext', evB, htvrB⟩ :=
                      ihM (b.size + Fir.jweight J) hbMeas b J rfl fid fsh retR vm jenv _ offs ld0
                        stA stB p.2 ρ loc0 h v
                        hretEq hretCore (hbOk hAltsOk) (hbNd hcpNd.1) (hbNoW hnoW.1) (hbCore hcoreCode.1)
                        (hbNf (codeNarrowFree_case hnf).1)
                        hvmCore hjCore hbCode (hdemB.trans hdemS1) (hlocVm0.mono hleA) (hlocJ0.mono hleA)
                        (hlocOffs0.mono hleA) (hlocLoaded0.mono hleA) (hlocLoc0.mono hleA)
                        (fun g hg => hlifS1 g (hlifB g hg))
                        hEnvOk henv0 hSVals0 (scopeCovered_case_alt hbMem hSCov0) hjenv0 hnzB hoffs0 hloaded0
                        heval hlim
                    exact ⟨dB, wB, h', ext', hRunSelected p.2 dB wB h' (Or.inl hfind') evB, htvrB⟩
                  | none =>
                    obtain ⟨hevN, hlimN⟩ := hNone hfind
                    rw [hevN] at heval
                    rw [hlimN] at hlim
                    cases dOpt with
                    | none => cases heval
                    | some dc =>
                      obtain ⟨de, hcodeD, hdSome⟩ := tOptE_some_inv_fwd hdOpt
                      cases hOptOk with
                      | present hdcOk =>
                        have hdcMeas : dc.size + Fir.jweight J < m := by
                          rw [← hmeas]; simp only [Code.size, Code.optSize]; omega
                        obtain ⟨dB, wB, h', ext', evB, htvrB⟩ :=
                          ihM (dc.size + Fir.jweight J) hdcMeas dc J rfl fid fsh retR vm jenv nz offs ld0
                            s1 s2 de ρ loc0 h v
                            hretEq hretCore hdcOk hcpNd.2 hnoW.2 hcoreCode.2 (codeNarrowFree_case hnf).2 hvmCore hjCore hcodeD hdemS2
                            (hlocVm0.mono hleAlts.nextLocal) (hlocJ0.mono hleAlts.nextLocal)
                            (hlocOffs0.mono hleAlts.nextLocal) (hlocLoaded0.mono hleAlts.nextLocal)
                            (hlocLoc0.mono hleAlts.nextLocal) hlifS2
                            hEnvOk henv0 hSVals0 (scopeCovered_case_opt hSCov0) hjenv0 hnz hoffs0 hloaded0
                            heval hlim
                        exact ⟨dB, wB, h', ext', hRunSelected de dB wB h' (Or.inr ⟨hfind, hdSome⟩) evB, htvrB⟩
              cases rx with
              | data did =>
                by_cases hptr : dataIsPtr P cert feat did = true
                · dsimp only [cx] at hcode
                  simp only [hptr, ↓reduceIte] at hcode
                  cases hll : lookupLoaded loaded x did with
                  | some vx =>
                    simp only [hll] at hcode
                    obtain ⟨altEs, s1, halts, hcode⟩ := tBind_ok_inv hcode
                    obtain ⟨dE, s2, hdOpt, hcase⟩ := tBind_ok_inv hcode
                    obtain ⟨_, vxFir, nd0, _, _, hρx, hlocVx, hnd0⟩ :=
                      hloaded x vx did (lookupLoaded_eq_some hll)
                    exact hCaseCore vx loaded st s1 s2 altEs dE e locals nd0 vxFir
                      halts hdOpt hcase hρx hlocVx hnd0
                      hlocVm hlocJ hlocOffs hlocLoaded hlocLocals henv hSVals hSCov hjenv hoffs hloaded
                  | none =>
                    simp only [hll] at hcode
                    obtain ⟨_, hcode⟩ := tFreshLocal_step_inv_fwd hcode (fun _ => rfl)
                    obtain ⟨altEs, s1, halts, hcode⟩ := tBind_ok_inv hcode
                    obtain ⟨dE, s2, hdOpt, hcode⟩ := tBind_ok_inv hcode
                    obtain ⟨ce, s3, hcase, hcode⟩ := tBind_ok_inv hcode
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
                    obtain ⟨rfl, rfl⟩ := hcode
                    obtain ⟨vxFir, wNode, hρx, hnd0, evLoad⟩ :=
                      evalExprN_load_ptr_data_fwd (world := world) hlook hptr henv (scopeCovered_case_scrut hlook hSCov)
                    have hfreshVm0 : localName st.nextLocal ∉ vm.map fun p => p.2.1 :=
                      hlocVm.not_mem (Nat.le_refl _)
                    have hfreshJ0 : localName st.nextLocal ∉ jenv.flatMap fun je => je.capVars.map Prod.fst :=
                      hlocJ.not_mem (Nat.le_refl _)
                    have hfreshOffs0 : localName st.nextLocal ∉ offs.map fun p => p.2.1 :=
                      hlocOffs.not_mem (Nat.le_refl _)
                    have hfreshLoaded0 : localName st.nextLocal ∉ loaded.map fun p => p.2.1 :=
                      hlocLoaded.not_mem (Nat.le_refl _)
                    have hlocLoc1 : AllLocalLt (st.nextLocal + 1) (((localName st.nextLocal, wNode) :: locals).map Prod.fst) := by
                      intro s hs
                      simp only [List.map_cons, List.mem_cons] at hs
                      rcases hs with rfl | htl
                      · exact ⟨st.nextLocal, by omega, rfl⟩
                      · exact hlocLocals.mono (Nat.le_succ _) s htl
                    obtain ⟨dC, wOut, h', ext', evCase, htvrOut⟩ :=
                      hCaseCore (localName st.nextLocal)
                        ((x, (localName st.nextLocal, did)) :: loaded.filter (·.1 != x))
                        { st with nextLocal := st.nextLocal + 1 } s1 s2 altEs dE ce
                        ((localName st.nextLocal, wNode) :: locals) wNode vxFir
                        halts hdOpt hcase hρx (by simp) hnd0
                        (hlocVm.mono (Nat.le_succ _)) (hlocJ.mono (Nat.le_succ _))
                        (hlocOffs.mono (Nat.le_succ _))
                        (AllLocalLt_loaded_insert_fwd hlocLoaded (Nat.lt_succ_self _) (Nat.le_succ _))
                        hlocLoc1
                        (henv.cons_unused hfreshVm0) (scopeValsOk_cons_unused hfreshVm0 hfreshJ0 hSVals)
                        (scopeCovered_cons_unused hSCov) (hjenv.cons_unused hfreshJ0)
                        (hoffs.cons_unused hfreshOffs0)
                        (hloaded.insert hlook hptr hρx hnd0 hfreshLoaded0)
                    refine ⟨dC, wOut, h', ext', ?_, htvrOut⟩
                    simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                      Aiur.Generic.Pattern.map]
                    exact mkF_let_bind (by simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad.mono (Nat.zero_le _)) evCase
                · have hptrf : dataIsPtr P cert feat did = false := Bool.eq_false_iff.mpr hptr
                  dsimp only [cx] at hcode
                  simp only [hptrf, Bool.false_eq_true, ↓reduceIte] at hcode
                  obtain ⟨altEs, s1, halts, hcode⟩ := tBind_ok_inv hcode
                  obtain ⟨dE, s2, hdOpt, hcase⟩ := tBind_ok_inv hcode
                  obtain ⟨wx, hlocx⟩ := scopeCovered_case_scrut hlook hSCov
                  obtain ⟨vxFir, hρx, htvrX⟩ := henv.rel x nx (.data did) wx hlook hlocx
                  exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
                    halts hdOpt hcase hρx hlocx (TVR_data_noPtr_inv hptrf htvrX)
                    hlocVm hlocJ hlocOffs hlocLoaded hlocLocals henv hSVals hSCov hjenv hoffs hloaded
              | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
                obtain ⟨altEs, s1, halts, hcode⟩ := tBind_ok_inv hcode
                obtain ⟨dE, s2, hdOpt, hcase⟩ := tBind_ok_inv hcode
                obtain ⟨wx, hlocx⟩ := scopeCovered_case_scrut hlook hSCov
                obtain ⟨vxFir, hρx, htvrX⟩ := henv.rel x nx _ wx hlook hlocx
                exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
                  halts hdOpt hcase hρx hlocx htvrX
                  hlocVm hlocJ hlocOffs hlocLoaded hlocLocals henv hSVals hSCov hjenv hoffs hloaded
        | ret a =>
          cases hCodeOk with
          | ret hArgOk =>
            unfold tCodeE at hcode
            rw [Fir.eval_ret] at heval
            have haEv : a.eval ρ = some v := Fir.Proof.Shape.ofOption_ok heval
            have hvOk : ValOk cert dummyEnc fsh.ret v := Fir.Proof.Shape.argSound hEnvOk hArgOk haEv
            obtain ⟨_, d, w, h', ext', ev, htvr⟩ :=
              eval_tArgE_complete fw hwf hdatas hvmCore henv (scopeCovered_ret hSCov)
                hretCore hcode hdemLp haEv (hretEq ▸ FwdTargetOk.of_valOk hvOk)
            exact ⟨d, w, h', ext', ev, htvr⟩
        | tcall g as =>
          cases hCodeOk with
          | tcall hArgsOk hRetLe =>
            unfold tCodeE at hcode
            dsimp only [cx] at hcode
            cases hfun : P.fun? g with
            | none => simp only [hfun] at hcode; exact False.elim (tLift_throw_elim hcode (fun _ _ => rfl))
            | some gd =>
              simp only [hfun] at hcode
              by_cases hsz : g < P.size
              · simp only [hsz, ↓reduceIte] at hcode
                by_cases har : (as.length == gd.params.length) = true
                · simp only [har, ↓reduceIte] at hcode
                  obtain ⟨argEs, s1, hmap, hco⟩ := tBind_ok_inv hcode
                  rw [Fir.eval_tcall] at heval
                  rw [FirEvalWithinLimit_tcall] at hlim
                  cases hvsEv : evalArgs ρ as with
                  | none => simp [hvsEv, Sem.Result.ofOption, Sem.Result.bind] at heval
                  | some vs =>
                    simp only [hvsEv, Sem.Result.ofOption, Sem.Result.bind_ok] at heval
                    simp only [hvsEv] at hlim
                    obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfun
                    have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var :=
                      paramsOk_eq_map_fwd hgParamsOk
                    obtain ⟨_, _, _, hgRetCore, hgParamCore, _⟩ := coreProgram_funInfo hcore hfun hsz
                    have hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs :=
                      Fir.Proof.Shape.argsSound hEnvOk as (cert.fn g).params vs hArgsOk hvsEv
                    have htargetsCore : ∀ r ∈ ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p)),
                        isNatCoreRep r = true := by
                      intro r hr; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; exact hgParamCore p hp
                    have htokArgs : ∀ i (hi : i < ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p)).length)
                        (hvi : i < vs.length),
                        FwdTargetOk P cert feat (((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p))[i]) vs[i] := by
                      intro i hi hvi
                      have hσLen : i < (cert.fn g).params.length := by
                        rw [hgParamsEq]; simp only [List.length_map] at hi ⊢; exact hi
                      have hvok := Fir.Proof.Shape.valsOk_get _ _ hvsOk i _ _
                        (List.getElem?_eq_getElem hσLen) (List.getElem?_eq_getElem hvi)
                      have hEqRep : ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p))[i] =
                          repOf P cert feat ((cert.fn g).params[i]) := by
                        simp only [hgParamsEq, List.getElem_map]
                      rw [hEqRep]; exact FwdTargetOk.of_valOk hvok
                    have hdemS1 : DemandLe s1.demand lp.demand := (coerceE_spec hco).1.demand.trans hdemLp
                    obtain ⟨_, dArgs, argWs, hm1, extA, evArgs, htvrsArgs⟩ :=
                      eval_tArgEs_complete fw hwf hdatas hvmCore (by simp [beq_iff_eq.mp har]) henv
                        (scopeCovered_tcall hSCov) htargetsCore hmap hdemS1 hvsEv htokArgs
                    obtain ⟨dCall, wCall, hm2, extC, evCall, htvrCall⟩ :=
                      hFunFwd k (Nat.le_refl k) g gd hfun hsz vs argWs hm1 v htvrsArgs hvsOk heval hlim
                    have hvOk : ValOk cert dummyEnc fsh.ret v :=
                      Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hRetLe (evalCall_valOk_fwd hchk hsz hvsOk heval)
                    have hlimV : ValWithinLimit v := TVR_valWithinLimit hdatas hgRetCore htvrCall
                    have evCallExpr : EvalExprN world (max dArgs (dCall + 1)) [] locals
                        (qualifyExprF F (callE (funName g) argEs)) h wCall hm2 := by
                      simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName,
                        Option.map_some, Aiur.Generic.Expr.map, List.map_map]
                      refine .call (Nat.lt_of_lt_of_le (Nat.lt_succ_self dCall) (Nat.le_max_right _ _))
                        (evArgs.mono (Nat.le_max_left _ _)) ?_
                      simpa [instanceName, Instance.symbol] using evCall
                    obtain ⟨dCo, wOut, hm3, _, extCo, evCo, htvrOut⟩ :=
                      eval_coerceE_complete fw hwf hdatas hco hdemLp hgRetCore hretCore
                        hlimV (hretEq ▸ FwdTargetOk.of_valOk hvOk) evCallExpr htvrCall
                    exact ⟨dCo, wOut, hm3, (extA.trans extC).trans extCo, evCo, htvrOut⟩
                · have harf : (as.length == gd.params.length) = false := Bool.eq_false_iff.mpr har
                  simp only [harf, Bool.false_eq_true, ↓reduceIte] at hcode
                  obtain ⟨_, _, h1, _⟩ := tBind_ok_inv hcode
                  exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
              · simp only [hsz, ↓reduceIte] at hcode
                obtain ⟨_, _, h1, _⟩ := tBind_ok_inv hcode
                exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
        | trap =>
          rw [Fir.eval] at heval; cases heval
    intro fid fsh retR vm jenv nz offs loaded c st st' e ρ J locals h v
    exact byMeas (c.size + Fir.jweight J) c J rfl fid fsh retR vm jenv nz offs loaded st st' e ρ locals h v

/-! #### Top-Level Internal & Entry Forward Simulation Theorems -/

/-- **Depth-Bounded Typed Forward Simulation Theorem (`EvalFnN`)**:
any terminating `Fir.evalCall P k f vs = .ok v` within the 56-bit execution trace
`FirEvalCallWithinLimit P k f vs` on `TVR`-related arguments `vs, ws` constructively
produces an `EvalFnN world d (qualified (funName f)) ws h w h'` derivation with
`Heap.Extends h h'` and `TVR P cert (scanFeatures P) h' (repOf (cert.fn f).ret) v w`. -/
theorem typed_forward_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F) (fw : TypedForwardWorld P cert sched lp enums world)
    (hcore : coreProgram P cert = true)
    {k : Nat} {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h : Heap F} {v : Fir.Val}
    (htvrs : TVRs P cert (scanFeatures P) h
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (hcall : Fir.evalCall P k f vs = .ok v)
    (hlim : FirEvalCallWithinLimit P k f vs) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalFnN world d (qualified (funName f)) ws h w h' ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v w :=
  tFunFwd_of_tCodeFwd fc fw hcore (fun k' _ => eval_tCodeE_complete fc fw hcore k')
    k (Nat.le_refl k) f fd hfun hsz vs ws h v htvrs hvsOk hcall hlim

/-- **Whole-Program Typed Forward Simulation Theorem (`EvalFn`)**:
any terminating `Fir.evalCall P k f vs = .ok v` within `FirEvalCallWithinLimit P k f vs`
on `TVR`-related arguments `vs, ws` constructively produces an `EvalFn` derivation of
`Prog::f<f>` returning `w` with `TVR P cert (scanFeatures P) h' retR v w`. -/
theorem typed_forward_sound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F) (fw : TypedForwardWorld P cert sched lp enums world)
    (hcore : coreProgram P cert = true)
    {k : Nat} {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h : Heap F} {v : Fir.Val}
    (htvrs : TVRs P cert (scanFeatures P) h
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (hcall : Fir.evalCall P k f vs = .ok v)
    (hlim : FirEvalCallWithinLimit P k f vs) :
    ∃ w h', Heap.Extends h h' ∧
      EvalFn world (qualified (funName f)) ws h w h' ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v w := by
  obtain ⟨_, w, h', ext', evN, htvr⟩ :=
    typed_forward_sound_N fc fw hcore hfun hsz htvrs hvsOk hcall hlim
  exact ⟨w, h', ext', evN.toEvalFn, htvr⟩

private theorem eval_tEntry_args_fwd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwf : cert.WF) (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {locals : Environment F Nat} :
    ∀ {items : List (Nat × Shape)} {ns : List Nat} {argEs : List Lower.Expr}
      {st st' : TState} {h : Heap F},
      items.length = ns.length →
      (items ≠ [] → lp.demand.needCheckU56 = true) →
      (∀ p ∈ items, (Shape.natLt natLimit).le p.2 = true ∧
        isNatCoreRep (repOf P cert (scanFeatures P) p.2) = true) →
      (∀ n ∈ ns, n < natLimit) →
      List.Forall₂ (fun (p : Nat × Shape) (n : Nat) =>
        locals.find? (·.1 == entryParamName p.1) = some (entryParamName p.1, .field (n : F)))
        items ns →
      ((items.map fun (j, σ) => (j, repOf P cert (scanFeatures P) σ)).mapM (m := TLowerM)
        fun (j, pr) =>
          coerceE { P, cert, feat := scanFeatures P, sched } (.nat natLimit) pr
            (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st =
        .ok (argEs, st') →
      DemandLe st'.demand lp.demand →
      ∃ d ws h', Heap.Extends h h' ∧
        EvalArgsN world d [] locals (argEs.map (qualifyExprF F)) h ws h' ∧
        TVRs P cert (scanFeatures P) h' (items.map fun p => repOf P cert (scanFeatures P) p.2)
          (ns.map fun n => .lit (.nat n)) ws
  | [], [], _, _, _, h, _, _, _, _, _, hmap, _ => by
    simp only [List.map_nil, List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    exact ⟨0, [], h, Heap.Extends.refl h, .nil, .nil⟩
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _, _, _ => by cases hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _, _, _ => by cases hlen
  | (j, σ) :: rest, n :: ntl, argEs, st, st', h, hlen, hchk56, hall, hns, hlocs, hmap, hdem => by
    simp only [List.map_cons, List.mapM_cons] at hmap
    obtain ⟨e0, st1, hco0, hmap⟩ := tBind_ok_inv hmap
    obtain ⟨etl, st2, htl, hmap⟩ := tBind_ok_inv hmap
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    have hdemTl : ∀ (ls : List (Nat × Rep)) s0 s1 rs,
        ls.mapM (m := TLowerM) (fun (j, pr) =>
          coerceE { P, cert, feat := scanFeatures P, sched } (.nat natLimit) pr
            (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) s0 = .ok (rs, s1) →
        DemandLe s0.demand s1.demand := by
      intro ls; induction ls with
      | nil =>
        intro s0 s1 rs hm
        simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨_, rfl⟩ := hm; exact DemandLe.refl _
      | cons hd tl ih =>
        intro s0 s1 rs hm
        rw [List.mapM_cons] at hm
        obtain ⟨_, sa, h1, hm⟩ := tBind_ok_inv hm
        obtain ⟨_, sb, h2, hm⟩ := tBind_ok_inv hm
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨_, rfl⟩ := hm
        exact (coerceE_spec h1).1.demand.trans (ih sa sb _ h2)
    have hdem1 : DemandLe st1.demand lp.demand := (hdemTl _ st1 st2 etl htl).trans hdem
    have hneed56 : lp.demand.needCheckU56 = true := hchk56 (by simp)
    have htierNe : lp.tier ≠ .none :=
      lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneed56])
    have hprov56 := fw.providesCheckU56 (Or.inl hneed56)
    have hbc := fw.byteCheck htierNe
    obtain ⟨hleσ, hcoreσ⟩ := hall (j, σ) List.mem_cons_self
    have hnLt : n < natLimit := hns n List.mem_cons_self
    cases hlocs with
    | cons hloc0 hlocsTl =>
      have evCheck : EvalFnN world 2 (qualified "check_u56") [.field (n : F)] h (.tuple []) h :=
        evalFnN_check_u56_mk fw.hints hbc hprov56 hnLt h
      have evSeq : EvalExprN world 3 [] locals
          (qualifyExprF F (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j))))
          h (.field (n : F)) h := by
        simp only [seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map, Option.map_some, List.map_cons, List.map_nil]
        have hq56 : qualifyName "check_u56" = qualified "check_u56" := by
          simp [qualifyName, Lower.hasDoubleColon, qualified, moduleName]
        rw [hq56]
        refine mkF_let_wild (.call (by decide : 2 < 3) (.cons (.var hloc0) .nil)
          (by simpa [instanceName, Instance.symbol] using evCheck)) (.var hloc0)
      have hvok0 : ValOk cert dummyEnc σ (.lit (.nat n)) :=
        Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hleσ (.natLt hnLt)
      obtain ⟨d1, w0, h1, _, ext1, ev0, htvr0⟩ :=
        eval_coerceE_complete fw hwf hdatas hco0 hdem1 rfl hcoreσ (.nat hnLt)
          (FwdTargetOk.of_valOk hvok0) evSeq (.nat (by simp [hnLt]))
      obtain ⟨d2, wtl, h2, ext2, evTl, htvrsTl⟩ :=
        eval_tEntry_args_fwd fw hwf hdatas (Nat.succ.inj hlen) (fun _ => hneed56)
          (fun p hp => hall p (List.mem_cons_of_mem _ hp))
          (fun m hm => hns m (List.mem_cons_of_mem _ hm)) hlocsTl htl hdem
      refine ⟨max d1 d2, w0 :: wtl, h2, ext1.trans ext2, ?_, .cons (htvr0.extend ext2) htvrsTl⟩
      simp only [List.map_cons]
      exact .cons (ev0.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))

/-- **Typed Entrypoint Forward Simulation Theorem (`Prog::main<i>`):**
given any terminating `Fir.run P k f (ns.map (.lit ∘ .nat)) = .ok v` within
`FirEvalCallWithinLimit` for `< 2^56` `Nat` arguments `ns` on an exported function
`P.exports[i]? = some f`, constructively produces an `EvalFn` derivation of
`Prog::main<i>` on raw `Field` inputs `ns.map (.field ∘ Nat.cast)` returning `w` with
`TVR P cert (scanFeatures P) h' (repOf (cert.fn f).ret) v w` and
`lp.exportReps[i]? = some retR`. -/
theorem typed_entry_forward_sound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F) (fw : TypedForwardWorld P cert sched lp enums world)
    (hnc : natCoreProgram P cert = true)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {ns : List Nat} {k : Nat} {v : Fir.Val}
    (hns : ∀ n ∈ ns, n < natLimit)
    (hrun : Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v)
    (hlim : FirEvalCallWithinLimit P k f (ns.map fun n => .lit (.nat n))) :
    ∃ d w h',
      lp.exportReps[i]? = some (repOf P cert (scanFeatures P) (cert.fn f).ret) ∧
      EvalFnN world d (qualified (entryName i)) (ns.map fun (n : Nat) => .field (n : F)) [] w h' ∧
      EvalFn world (qualified (entryName i)) (ns.map fun (n : Nat) => .field (n : F)) [] w h' ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v w := by
  have hchk := natCoreProgram_checked hnc
  have hwf := hchk.wf
  have hdatas := natCoreProgram_datasNatCoreReps hnc
  obtain ⟨fd, st1, st2, argEs, hfun, hsz, hrepGet, hchk56, hmap, hdem2, hprovEnt⟩ := fw.hasEntry_fwd hexp
  obtain ⟨_, _, _, _, hparamCore, _⟩ := natCoreProgram_funInfo hnc hfun hsz
  obtain ⟨hpsOk, _⟩ := hchk.funs f fd hfun
  have hparamsEq : (cert.fn f).params = (fd.params.map Prod.fst).map (cert.fn f).var :=
    paramsOk_eq_map_fwd hpsOk
  have hcall : Fir.evalCall P k f (ns.map fun n => .lit (.nat n)) = .ok v := by
    simpa [Fir.run_eq] using hrun
  have hnsLen : ns.length = fd.params.length := by
    cases k with
    | zero =>
      rw [Fir.evalCall_of P 0 hfun] at hcall
      unfold Fir.callFun at hcall
      split at hcall <;> simp [Sem.later] at hcall
    | succ k' =>
      rw [Fir.evalCall_of P (k' + 1) hfun] at hcall
      unfold Fir.callFun at hcall
      split at hcall
      · rename_i hlen; simpa using hlen
      · cases hcall
  set σs := (fd.params.map Prod.fst).map (cert.fn f).var
  have hlenσs : σs.length = fd.params.length := by simp [σs]
  have hitemsMap :
      (((List.range fd.params.length).zip σs).map fun (j, σ) => (j, repOf P cert (scanFeatures P) σ)) =
      (List.range fd.params.length).zip
        ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)) := by
    have hzipMap : ∀ {α β γ : Type} (l1 : List α) (l2 : List β) (g : β → γ),
        (l1.zip l2).map (fun (a, b) => (a, g b)) = l1.zip (l2.map g) := by
      intro _ _ _ l1; induction l1 with
      | nil => intro _ _; rfl
      | cons _ tl ih =>
        intro l2 g; cases l2 with | nil => rfl | cons _ tl2 => simp [ih]
    rw [hzipMap, List.map_map]; rfl
  have hmap' : ((((List.range fd.params.length).zip σs).map
      fun (j, σ) => (j, repOf P cert (scanFeatures P) σ)).mapM (m := TLowerM)
      fun (j, pr) =>
        coerceE { P, cert, feat := scanFeatures P, sched } (.nat natLimit) pr
          (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st1 =
      .ok (argEs, st2) := by
    rw [hitemsMap]; exact hmap
  have hchk56Items : ((List.range fd.params.length).zip σs) ≠ [] → lp.demand.needCheckU56 = true := by
    intro hne; apply hchk56
    cases hlen0 : fd.params.length with
    | zero => simp [hlen0] at hne
    | succ _ => omega
  have hallItems : ∀ p ∈ (List.range fd.params.length).zip σs,
      (Shape.natLt natLimit).le p.2 = true ∧
      isNatCoreRep (repOf P cert (scanFeatures P) p.2) = true := by
    intro p hp
    obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
    rw [← hqEq]
    exact ⟨natCoreProgram_exportParam_le hnc hexp hfun q hq, hparamCore q hq⟩
  set fieldArgs : List (SourceValue F) := ns.map fun (n : Nat) => .field (n : F)
  set entLocals : Environment F Nat := ((List.range fd.params.length).map entryParamName).zip fieldArgs
  have hlocsF2 : List.Forall₂ (fun (p : Nat × Shape) (n : Nat) =>
      entLocals.find? (·.1 == entryParamName p.1) = some (entryParamName p.1, .field (n : F)))
      ((List.range fd.params.length).zip σs) ns := by
    have hndEnt : ((List.range fd.params.length).map entryParamName).Nodup :=
      List.Nodup.map (fun _ _ heq => entryParamName_inj heq) List.nodup_range
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlenσs, hnsLen], fun idx hi1 hi2 => ?_⟩
    have hiFd : idx < fd.params.length := by simp [hlenσs] at hi1; exact hi1
    simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_range]
    apply find?_zip_of_nodup hndEnt
    have hidxZip : idx < entLocals.length := by simp [entLocals, fieldArgs, hnsLen, hiFd]
    have hmemZip : entLocals[idx] ∈ entLocals := List.getElem_mem hidxZip
    simpa [entLocals, fieldArgs, List.getElem_zip] using hmemZip
  obtain ⟨dArgs, ws, hm, _, evArgs, htvrs⟩ :=
    eval_tEntry_args_fwd fw hwf hdatas (by simp [hlenσs, hnsLen]) hchk56Items hallItems hns hlocsF2 hmap' hdem2
  have hmapSnd : ((List.range fd.params.length).zip σs).map Prod.snd = σs :=
    List.map_snd_zip (by simp [hlenσs])
  have htvrs' : TVRs P cert (scanFeatures P) hm
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p))
      (ns.map fun n => .lit (.nat n)) ws := by
    have hmapRep : (((List.range fd.params.length).zip σs).map fun p => repOf P cert (scanFeatures P) p.2) =
        (fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p) := by
      have : (((List.range fd.params.length).zip σs).map fun p => repOf P cert (scanFeatures P) p.2) =
          (((List.range fd.params.length).zip σs).map Prod.snd).map (repOf P cert (scanFeatures P)) := by
        rw [List.map_map]; rfl
      rw [this, hmapSnd, List.map_map]; rfl
    rwa [← hmapRep]
  have hvsOk : ValsOk cert dummyEnc (cert.fn f).params (ns.map fun n => .lit (.nat n)) := by
    rw [hparamsEq]
    have hgo : ∀ (ps : List Var) (ms : List Nat),
        ps.length = ms.length →
        (∀ p ∈ ps, (Shape.natLt natLimit).le ((cert.fn f).var p) = true) →
        (∀ m ∈ ms, m < natLimit) →
        ValsOk cert dummyEnc (ps.map (cert.fn f).var) (ms.map fun n => .lit (.nat n)) := by
      intro ps; induction ps with
      | nil => intro ms hl _ _; cases ms with | nil => exact .nil | cons _ _ => cases hl
      | cons p pt ih =>
        intro ms hl hle hm
        cases ms with
        | nil => cases hl
        | cons m mt =>
          exact .cons
            (Fir.Proof.Shape.leSound dummyEnc cert _ _ _ (hle p List.mem_cons_self) (.natLt (hm m List.mem_cons_self)))
            (ih mt (Nat.succ.inj hl) (fun q hq => hle q (List.mem_cons_of_mem _ hq))
              (fun k hk => hm k (List.mem_cons_of_mem _ hk)))
    exact hgo (fd.params.map Prod.fst) ns (by simp [hnsLen])
      (natCoreProgram_exportParam_le hnc hexp hfun) hns
  obtain ⟨dFun, wOut, h', _, evFun, htvrOut⟩ :=
    typed_forward_sound_N fc fw (natCoreProgram_coreProgram hnc) hfun hsz htvrs' hvsOk hcall hlim
  have hfieldTys : fieldArgs.map Value.type =
      ((List.range fd.params.length).map fun j => (entryParamName j, Aiur.Ty.field)).map Prod.snd := by
    simp only [fieldArgs, List.map_map, Function.comp_def, Value.type, List.map_const',
      List.length_range, hnsLen]
  have hfieldWf : (fieldArgs.map (Generic.wellFormed enums)).all id = true := by
    simp [fieldArgs, Generic.wellFormed]
  have hprepEnt := hprovEnt fieldArgs hfieldTys hfieldWf
  have hentFst : (((List.range fd.params.length).map fun j => (entryParamName j, Aiur.Ty.field)).map Prod.fst) =
      (List.range fd.params.length).map entryParamName := by
    simp [List.map_map, Function.comp_def]
  rw [hentFst] at hprepEnt
  have evEntryN : EvalFnN world (max dArgs (dFun + 1)) (qualified (entryName i)) fieldArgs [] wOut h' := by
    refine .intro hprepEnt ?_
    simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName, Option.map_some,
      Aiur.Generic.Expr.map]
    rw [map_qualifyExprF_fwd]
    exact .call (Nat.lt_of_lt_of_le (Nat.lt_succ_self dFun) (Nat.le_max_right _ _))
      (evArgs.mono (Nat.le_max_left _ _)) (by simpa [instanceName, Instance.symbol] using evFun)
  exact ⟨max dArgs (dFun + 1), wOut, h', hrepGet, evEntryN, evEntryN.toEvalFn, htvrOut⟩

end MainForwardProof

/-! ### Section 3B.6 — Static Overflow-Free Discharge over `TypedForwardDom` -/

section StaticOverflowFreeDischarge

/-- Environment-wide 56-bit value bound: every bound FIR value satisfies `ValWithinLimit`. -/
def EnvWithinLimit (ρ : Env) : Prop :=
  ∀ x v, ρ.get? x = some v → ValWithinLimit v

private theorem envWithinLimit_leaf : EnvWithinLimit .leaf := by
  intro x v h; simp [Src.NatMap.get?] at h

private theorem envWithinLimit_insert {ρ : Env} {x : Var} {v : Fir.Val}
    (hρ : EnvWithinLimit ρ) (hv : ValWithinLimit v) :
    EnvWithinLimit (ρ.insert x v) := by
  intro y w hy
  by_cases hyx : y = x
  · subst hyx
    rw [Src.NatMap.get?_insert_self] at hy
    cases hy; exact hv
  · rw [FirFacts.get?_insert_ne _ _ (Ne.symm hyx)] at hy
    exact hρ y w hy

private theorem envWithinLimit_bindAll {ρ : Env} :
    ∀ {ps : List Var} {vs : List Fir.Val},
      EnvWithinLimit ρ → (∀ v ∈ vs, ValWithinLimit v) →
      EnvWithinLimit (Fir.bindAll ρ ps vs)
  | [], _, hρ, _ => hρ
  | _ :: _, [], hρ, _ => hρ
  | _ :: pt, v :: vt, hρ, hvs =>
    envWithinLimit_bindAll (ps := pt) (vs := vt)
      (envWithinLimit_insert hρ (hvs v List.mem_cons_self))
      (fun u hu => hvs u (List.mem_cons_of_mem _ hu))

private theorem valWithinLimit_of_tvrs {P : Program} {cert : ShapeCert} {feat : Features}
    {F : Type} [Field F] {h : Heap F}
    (hdatas : datasNatCoreReps P cert feat = true) :
    ∀ {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      (∀ r ∈ rs, isNatCoreRep r = true) →
      TVRs P cert feat h rs vs ws →
      ∀ v ∈ vs, ValWithinLimit v
  | [], [], [], _, .nil, _, hm => by cases hm
  | r :: rt, v :: vt, _ :: wt, hcore, .cons htvr htl, u, hm => by
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact TVR_valWithinLimit hdatas (hcore r List.mem_cons_self) htvr
    · exact valWithinLimit_of_tvrs hdatas (fun r' hr' => hcore r' (List.mem_cons_of_mem _ hr')) htl u hmem

/-! #### Public Mirrors of `TypedLower.typedOverflowFree` & Top-Down Equivalence -/

private def wordRepOf' : IxCC.Src.Width → Rep
  | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64

private def argRep?' (P : Program) (cert : ShapeCert) (feat : Features)
    (fsh : FunShapes) : Arg → Option Rep
  | .var x => some (repOf P cert feat (fsh.var x))
  | .lit (.nat n) => if n < natLimit then some (.nat (n + 1)) else none
  | .lit (.str _) => some .obj
  | .erased => some .irr

private def safeArgFor' (P : Program) (cert : ShapeCert) (feat : Features)
    (fsh : FunShapes) (a : Arg) (target : Rep) : Bool :=
  match a, target with
  | .lit (.nat n), .w64 => decide (n < 2 ^ 64)
  | _, _ =>
    match argRep?' P cert feat fsh a with
    | some ra => safeCoerceTyped ra target
    | none => false

private def isBoolTarget' : Rep → Bool
  | .enum _ | .obj => true
  | _ => false

private def primOverflowFree' (P : Program) (cert : ShapeCert) (feat : Features)
    (fsh : FunShapes) (op : Prim) (as : List Arg) (target : Rep) : Bool :=
  match op with
  | .natPred =>
    match as with
    | [a] =>
      match argRep?' P cert feat fsh a with
      | some ra => ra.isFieldNat && safeCoerceTyped (.nat ra.fieldBound) target
      | none => false
    | _ => false
  | .natAdd =>
    match as with
    | [a, b] =>
      match argRep?' P cert feat fsh a, argRep?' P cert feat fsh b with
      | some ra, some rb =>
        ra.isFieldNat && rb.isFieldNat &&
        ((ra.fieldBound + rb.fieldBound ≤ natLimit &&
            safeCoerceTyped (.nat (ra.fieldBound + rb.fieldBound)) target) ||
         ((isLitNat 0 a || isLitNat 0 b) &&
            safeCoerceTyped (.nat (max ra.fieldBound rb.fieldBound)) target))
      | _, _ => false
    | _ => false
  | .natMul =>
    match as with
    | [a, b] =>
      match argRep?' P cert feat fsh a, argRep?' P cert feat fsh b with
      | some ra, some rb =>
        ra.isFieldNat && rb.isFieldNat &&
        ((ra.fieldBound * rb.fieldBound ≤ natLimit &&
            safeCoerceTyped (.nat (ra.fieldBound * rb.fieldBound)) target) ||
         ((isLitNat 0 a || isLitNat 0 b) && safeCoerceTyped (.nat 1) target) ||
         (isLitNat 1 a && safeCoerceTyped (.nat rb.fieldBound) target) ||
         (isLitNat 1 b && safeCoerceTyped (.nat ra.fieldBound) target))
      | _, _ => false
    | _ => false
  | .natSub | .natDiv | .natShr =>
    match as with
    | [a, b] =>
      match argRep?' P cert feat fsh a, argRep?' P cert feat fsh b with
      | some ra, some rb =>
        ra.isFieldNat && rb.isFieldNat && safeCoerceTyped (.nat ra.fieldBound) target
      | _, _ => false
    | _ => false
  | .natMod =>
    match as with
    | [a, b] =>
      match argRep?' P cert feat fsh a, argRep?' P cert feat fsh b with
      | some ra, some rb =>
        let outB := match b with
          | .lit (.nat m) => if m > 0 then min ra.fieldBound m else ra.fieldBound
          | _ => ra.fieldBound
        ra.isFieldNat && rb.isFieldNat && safeCoerceTyped (.nat outB) target
      | _, _ => false
    | _ => false
  | .natGcd =>
    match as with
    | [a, b] =>
      match argRep?' P cert feat fsh a, argRep?' P cert feat fsh b with
      | some ra, some rb =>
        ra.isFieldNat && rb.isFieldNat &&
        safeCoerceTyped (.nat (max ra.fieldBound rb.fieldBound)) target
      | _, _ => false
    | _ => false
  | .natLand | .natLor | .natXor =>
    match as with
    | [a, b] =>
      match argRep?' P cert feat fsh a, argRep?' P cert feat fsh b with
      | some ra, some rb =>
        let outB := if ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then 256 else natLimit
        ra.isFieldNat && rb.isFieldNat && safeCoerceTyped (.nat outB) target
      | _, _ => false
    | _ => false
  | .natPow =>
    match as with
    | [a, b] =>
      match argRep?' P cert feat fsh a, argRep?' P cert feat fsh b with
      | some ra, some rb =>
        ra.isFieldNat && rb.isFieldNat &&
        ((isLitNat 0 b && safeCoerceTyped (.nat 2) target) ||
         (isLitNat 1 b && safeCoerceTyped (.nat ra.fieldBound) target) ||
         (isLitNat 0 a && safeCoerceTyped (.nat 2) target) ||
         (isLitNat 1 a && safeCoerceTyped (.nat 2) target))
      | _, _ => false
    | _ => false
  | .natShl =>
    match as with
    | [a, b] =>
      match argRep?' P cert feat fsh a, argRep?' P cert feat fsh b with
      | some ra, some rb =>
        ra.isFieldNat && rb.isFieldNat &&
        ((isLitNat 0 a && safeCoerceTyped (.nat 1) target) ||
         (isLitNat 0 b && safeCoerceTyped (.nat ra.fieldBound) target) ||
         match b with
         | .lit (.nat k) =>
           k < 56 && ra.fieldBound * (2 ^ k) ≤ natLimit &&
           safeCoerceTyped (.nat (ra.fieldBound * (2 ^ k))) target
         | _ => false)
      | _, _ => false
    | _ => false
  | .natBeq | .natBle | .natBlt =>
    match as with
    | [a, b] =>
      isBoolTarget' target &&
      let hasW64 :=
        (match a with | .var x => repOf P cert feat (fsh.var x) == .w64 | _ => false) ||
        (match b with | .var x => repOf P cert feat (fsh.var x) == .w64 | _ => false)
      if hasW64 then
        safeArgFor' P cert feat fsh a .w64 && safeArgFor' P cert feat fsh b .w64
      else
        match argRep?' P cert feat fsh a, argRep?' P cert feat fsh b with
        | some ra, some rb => ra.isFieldNat && rb.isFieldNat
        | _, _ => false
    | _ => false
  | .word w wop =>
    let wr := wordRepOf' w
    match wop, as with
    | .ofNat, [a] =>
      let argOk := match a with
        | .lit (.nat _) => true
        | _ =>
          match argRep?' P cert feat fsh a with
          | some ra =>
            match w with
            | .w8 | .w16 => ra.isFieldNat
            | .w32 | .w64 => ra.isFieldNat || ra == .w32 || ra == .w64
          | none => false
      argOk && safeCoerceTyped wr target
    | .toNat, [a] =>
      safeArgFor' P cert feat fsh a wr &&
      (match w with
       | .w64 => target == .w64
       | _ => safeCoerceTyped wr target)
    | .convert w', [a] =>
      safeArgFor' P cert feat fsh a wr && safeCoerceTyped (wordRepOf' w') target
    | _, _ =>
      as.all (safeArgFor' P cert feat fsh · wr) &&
      (if wop.isDecision then isBoolTarget' target else safeCoerceTyped wr target)
  | .arr _ => false

mutual

private def codeOverflowFree' (P : Program) (cert : ShapeCert) (feat : Features)
    (fsh : FunShapes) (retR : Rep) (jps : List (JoinId × List Var)) : Code → Bool
  | .bind y r k =>
    let target := repOf P cert feat (fsh.var y)
    let rhsOk : Bool := match r with
      | .arg a => safeArgFor' P cert feat fsh a target
      | .prim op as => primOverflowFree' P cert feat fsh op as target
      | .ctor c as =>
        match target with
        | .enum _ => as.isEmpty
        | .data d =>
          match cert.data? d with
          | some D =>
            match D.ctors.find? (·.1 == c.key) with
            | some (_, fl) =>
              as.length == fl.length &&
              (as.zip fl).all fun (a, sh) => safeArgFor' P cert feat fsh a (repOf P cert feat sh)
            | none => false
          | none => false
        | .obj => as.all (safeArgFor' P cert feat fsh · .obj)
        | _ => false
      | .proj z c i =>
        match repOf P cert feat (fsh.var z) with
        | .nat b => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat (min b natLimit)) target
        | .w8 => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat 256) target
        | .w16 => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat 65536) target
        | .data d =>
          match cert.data? d with
          | some D =>
            match D.ctors.find? (·.1 == c) with
            | some (_, fl) =>
              match fl[i]? with
              | some sh => safeCoerceTyped (repOf P cert feat sh) target
              | none => false
            | none => false
          | none => false
        | .obj => safeCoerceTyped .obj target
        | _ => false
      | .call g as =>
        match P.fun? g with
        | some gfd =>
          let gsh := cert.fn g
          as.length == gfd.params.length &&
          ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
            safeArgFor' P cert feat fsh a (repOf P cert feat (gsh.var gp))) &&
          safeCoerceTyped (repOf P cert feat gsh.ret) target
        | none => false
    rhsOk && codeOverflowFree' P cert feat fsh retR jps k
  | .jp j ps _ b k =>
    let jps' := (j, ps) :: jps
    codeOverflowFree' P cert feat fsh retR jps' b &&
    codeOverflowFree' P cert feat fsh retR jps' k
  | .jmp j as =>
    match jps.lookup j with
    | some ps =>
      as.length == ps.length &&
      (ps.zip as).all fun (p, a) => safeArgFor' P cert feat fsh a (repOf P cert feat (fsh.var p))
    | none => false
  | .case _ alts d =>
    altsOverflowFree' P cert feat fsh retR jps alts &&
    optOverflowFree' P cert feat fsh retR jps d
  | .ret a => safeArgFor' P cert feat fsh a retR
  | .tcall g as =>
    match P.fun? g with
    | some gfd =>
      let gsh := cert.fn g
      as.length == gfd.params.length &&
      ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
        safeArgFor' P cert feat fsh a (repOf P cert feat (gsh.var gp))) &&
      safeCoerceTyped (repOf P cert feat gsh.ret) retR
    | none => false
  | .trap => true

private def altsOverflowFree' (P : Program) (cert : ShapeCert) (feat : Features)
    (fsh : FunShapes) (retR : Rep) (jps : List (JoinId × List Var)) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    codeOverflowFree' P cert feat fsh retR jps b &&
    altsOverflowFree' P cert feat fsh retR jps rest

private def optOverflowFree' (P : Program) (cert : ShapeCert) (feat : Features)
    (fsh : FunShapes) (retR : Rep) (jps : List (JoinId × List Var)) : Option Code → Bool
  | none => true
  | some c => codeOverflowFree' P cert feat fsh retR jps c

end

mutual

private theorem codeOverflowFree_eq_poly_C
    (fCode : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → Code → Bool)
    (fAlts : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → List Alt → Bool)
    (fOpt : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → Option Code → Bool)
    (fPrim : Program → ShapeCert → Features → FunShapes → Prim → List Arg → Rep → Bool)
    (fSafe : Program → ShapeCert → Features → FunShapes → Arg → Rep → Bool)
    (hPrim : ∀ P cert feat fsh op as t, fPrim P cert feat fsh op as t = primOverflowFree' P cert feat fsh op as t)
    (hSafe : ∀ P cert feat fsh a t, fSafe P cert feat fsh a t = safeArgFor' P cert feat fsh a t)
    (hCode : ∀ P cert feat fsh retR jps c, fCode P cert feat fsh retR jps c = match c with
      | .bind y r k =>
        let target := repOf P cert feat (fsh.var y)
        let rhsOk : Bool := match r with
          | .arg a => fSafe P cert feat fsh a target
          | .prim op as => fPrim P cert feat fsh op as target
          | .ctor c as =>
            match target with
            | .enum _ => as.isEmpty
            | .data d =>
              match cert.data? d with
              | some D =>
                match D.ctors.find? (·.1 == c.key) with
                | some (_, fl) =>
                  as.length == fl.length &&
                  (as.zip fl).all fun (a, sh) => fSafe P cert feat fsh a (repOf P cert feat sh)
                | none => false
              | none => false
            | .obj => as.all (fSafe P cert feat fsh · .obj)
            | _ => false
          | .proj z c i =>
            match repOf P cert feat (fsh.var z) with
            | .nat b => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat (min b natLimit)) target
            | .w8 => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat 256) target
            | .w16 => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat 65536) target
            | .data d =>
              match cert.data? d with
              | some D =>
                match D.ctors.find? (·.1 == c) with
                | some (_, fl) =>
                  match fl[i]? with
                  | some sh => safeCoerceTyped (repOf P cert feat sh) target
                  | none => false
                | none => false
              | none => false
            | .obj => safeCoerceTyped .obj target
            | _ => false
          | .call g as =>
            match P.fun? g with
            | some gfd =>
              let gsh := cert.fn g
              as.length == gfd.params.length &&
              ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
                fSafe P cert feat fsh a (repOf P cert feat (gsh.var gp))) &&
              safeCoerceTyped (repOf P cert feat gsh.ret) target
            | none => false
        rhsOk && fCode P cert feat fsh retR jps k
      | .jp j ps _ b k =>
        let jps' := (j, ps) :: jps
        fCode P cert feat fsh retR jps' b && fCode P cert feat fsh retR jps' k
      | .jmp j as =>
        match jps.lookup j with
        | some ps =>
          as.length == ps.length &&
          (ps.zip as).all fun (p, a) => fSafe P cert feat fsh a (repOf P cert feat (fsh.var p))
        | none => false
      | .case _ alts d =>
        fAlts P cert feat fsh retR jps alts && fOpt P cert feat fsh retR jps d
      | .ret a => fSafe P cert feat fsh a retR
      | .tcall g as =>
        match P.fun? g with
        | some gfd =>
          let gsh := cert.fn g
          as.length == gfd.params.length &&
          ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
            fSafe P cert feat fsh a (repOf P cert feat (gsh.var gp))) &&
          safeCoerceTyped (repOf P cert feat gsh.ret) retR
        | none => false
      | .trap => true)
    (hAlts : ∀ P cert feat fsh retR jps alts, fAlts P cert feat fsh retR jps alts = match alts with
      | [] => true
      | .mk _ b :: rest => fCode P cert feat fsh retR jps b && fAlts P cert feat fsh retR jps rest)
    (hOpt : ∀ P cert feat fsh retR jps d, fOpt P cert feat fsh retR jps d = match d with
      | none => true
      | some c => fCode P cert feat fsh retR jps c) :
    ∀ (c : Code) P cert feat fsh retR jps,
      fCode P cert feat fsh retR jps c = codeOverflowFree' P cert feat fsh retR jps c
  | .bind y r k, P, cert, feat, fsh, retR, jps => by
    rw [hCode]; simp only [codeOverflowFree']
    have hk := codeOverflowFree_eq_poly_C fCode fAlts fOpt fPrim fSafe hPrim hSafe hCode hAlts hOpt
      k P cert feat fsh retR jps
    rw [hk]
    congr 1
    cases r with
    | arg a => exact hSafe P cert feat fsh a _
    | prim op as => exact hPrim P cert feat fsh op as _
    | ctor c as =>
      dsimp only
      cases repOf P cert feat (fsh.var y) with
      | data d =>
        dsimp only
        cases cert.data? d with
        | none => rfl
        | some D =>
          dsimp only
          cases D.ctors.find? (·.1 == c.key) with
          | none => rfl
          | some p => simp only [hSafe]
      | obj => simp only [hSafe]
      | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ => rfl
    | proj z c i => rfl
    | call g as =>
      dsimp only
      cases P.fun? g with
      | none => rfl
      | some gfd => simp only [hSafe]
  | .jp j ps r b k, P, cert, feat, fsh, retR, jps => by
    rw [hCode]; simp only [codeOverflowFree']
    rw [codeOverflowFree_eq_poly_C fCode fAlts fOpt fPrim fSafe hPrim hSafe hCode hAlts hOpt
          b P cert feat fsh retR ((j, ps) :: jps),
        codeOverflowFree_eq_poly_C fCode fAlts fOpt fPrim fSafe hPrim hSafe hCode hAlts hOpt
          k P cert feat fsh retR ((j, ps) :: jps)]
  | .jmp j as, P, cert, feat, fsh, retR, jps => by
    rw [hCode]; simp only [codeOverflowFree']
    cases jps.lookup j with
    | none => rfl
    | some ps => simp only [hSafe]
  | .case x alts d, P, cert, feat, fsh, retR, jps => by
    rw [hCode]; simp only [codeOverflowFree']
    rw [codeOverflowFree_eq_poly_A fCode fAlts fOpt fPrim fSafe hPrim hSafe hCode hAlts hOpt
          alts P cert feat fsh retR jps,
        codeOverflowFree_eq_poly_O fCode fAlts fOpt fPrim fSafe hPrim hSafe hCode hAlts hOpt
          d P cert feat fsh retR jps]
  | .ret a, P, cert, feat, fsh, retR, jps => by
    rw [hCode]; simp only [codeOverflowFree']; exact hSafe P cert feat fsh a retR
  | .tcall g as, P, cert, feat, fsh, retR, jps => by
    rw [hCode]; simp only [codeOverflowFree']
    cases P.fun? g with
    | none => rfl
    | some gfd => simp only [hSafe]
  | .trap, P, cert, feat, fsh, retR, jps => by rw [hCode]; rfl

private theorem codeOverflowFree_eq_poly_A
    (fCode : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → Code → Bool)
    (fAlts : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → List Alt → Bool)
    (fOpt : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → Option Code → Bool)
    (fPrim : Program → ShapeCert → Features → FunShapes → Prim → List Arg → Rep → Bool)
    (fSafe : Program → ShapeCert → Features → FunShapes → Arg → Rep → Bool)
    (hPrim : ∀ P cert feat fsh op as t, fPrim P cert feat fsh op as t = primOverflowFree' P cert feat fsh op as t)
    (hSafe : ∀ P cert feat fsh a t, fSafe P cert feat fsh a t = safeArgFor' P cert feat fsh a t)
    (hCode : ∀ P cert feat fsh retR jps c, fCode P cert feat fsh retR jps c = match c with
      | .bind y r k =>
        let target := repOf P cert feat (fsh.var y)
        let rhsOk : Bool := match r with
          | .arg a => fSafe P cert feat fsh a target
          | .prim op as => fPrim P cert feat fsh op as target
          | .ctor c as =>
            match target with
            | .enum _ => as.isEmpty
            | .data d =>
              match cert.data? d with
              | some D =>
                match D.ctors.find? (·.1 == c.key) with
                | some (_, fl) =>
                  as.length == fl.length &&
                  (as.zip fl).all fun (a, sh) => fSafe P cert feat fsh a (repOf P cert feat sh)
                | none => false
              | none => false
            | .obj => as.all (fSafe P cert feat fsh · .obj)
            | _ => false
          | .proj z c i =>
            match repOf P cert feat (fsh.var z) with
            | .nat b => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat (min b natLimit)) target
            | .w8 => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat 256) target
            | .w16 => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat 65536) target
            | .data d =>
              match cert.data? d with
              | some D =>
                match D.ctors.find? (·.1 == c) with
                | some (_, fl) =>
                  match fl[i]? with
                  | some sh => safeCoerceTyped (repOf P cert feat sh) target
                  | none => false
                | none => false
              | none => false
            | .obj => safeCoerceTyped .obj target
            | _ => false
          | .call g as =>
            match P.fun? g with
            | some gfd =>
              let gsh := cert.fn g
              as.length == gfd.params.length &&
              ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
                fSafe P cert feat fsh a (repOf P cert feat (gsh.var gp))) &&
              safeCoerceTyped (repOf P cert feat gsh.ret) target
            | none => false
        rhsOk && fCode P cert feat fsh retR jps k
      | .jp j ps _ b k =>
        let jps' := (j, ps) :: jps
        fCode P cert feat fsh retR jps' b && fCode P cert feat fsh retR jps' k
      | .jmp j as =>
        match jps.lookup j with
        | some ps =>
          as.length == ps.length &&
          (ps.zip as).all fun (p, a) => fSafe P cert feat fsh a (repOf P cert feat (fsh.var p))
        | none => false
      | .case _ alts d =>
        fAlts P cert feat fsh retR jps alts && fOpt P cert feat fsh retR jps d
      | .ret a => fSafe P cert feat fsh a retR
      | .tcall g as =>
        match P.fun? g with
        | some gfd =>
          let gsh := cert.fn g
          as.length == gfd.params.length &&
          ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
            fSafe P cert feat fsh a (repOf P cert feat (gsh.var gp))) &&
          safeCoerceTyped (repOf P cert feat gsh.ret) retR
        | none => false
      | .trap => true)
    (hAlts : ∀ P cert feat fsh retR jps alts, fAlts P cert feat fsh retR jps alts = match alts with
      | [] => true
      | .mk _ b :: rest => fCode P cert feat fsh retR jps b && fAlts P cert feat fsh retR jps rest)
    (hOpt : ∀ P cert feat fsh retR jps d, fOpt P cert feat fsh retR jps d = match d with
      | none => true
      | some c => fCode P cert feat fsh retR jps c) :
    ∀ (alts : List Alt) P cert feat fsh retR jps,
      fAlts P cert feat fsh retR jps alts = altsOverflowFree' P cert feat fsh retR jps alts
  | [], P, cert, feat, fsh, retR, jps => by rw [hAlts]; rfl
  | .mk _ b :: rest, P, cert, feat, fsh, retR, jps => by
    rw [hAlts]; simp only [altsOverflowFree']
    rw [codeOverflowFree_eq_poly_C fCode fAlts fOpt fPrim fSafe hPrim hSafe hCode hAlts hOpt
          b P cert feat fsh retR jps,
        codeOverflowFree_eq_poly_A fCode fAlts fOpt fPrim fSafe hPrim hSafe hCode hAlts hOpt
          rest P cert feat fsh retR jps]

private theorem codeOverflowFree_eq_poly_O
    (fCode : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → Code → Bool)
    (fAlts : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → List Alt → Bool)
    (fOpt : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → Option Code → Bool)
    (fPrim : Program → ShapeCert → Features → FunShapes → Prim → List Arg → Rep → Bool)
    (fSafe : Program → ShapeCert → Features → FunShapes → Arg → Rep → Bool)
    (hPrim : ∀ P cert feat fsh op as t, fPrim P cert feat fsh op as t = primOverflowFree' P cert feat fsh op as t)
    (hSafe : ∀ P cert feat fsh a t, fSafe P cert feat fsh a t = safeArgFor' P cert feat fsh a t)
    (hCode : ∀ P cert feat fsh retR jps c, fCode P cert feat fsh retR jps c = match c with
      | .bind y r k =>
        let target := repOf P cert feat (fsh.var y)
        let rhsOk : Bool := match r with
          | .arg a => fSafe P cert feat fsh a target
          | .prim op as => fPrim P cert feat fsh op as target
          | .ctor c as =>
            match target with
            | .enum _ => as.isEmpty
            | .data d =>
              match cert.data? d with
              | some D =>
                match D.ctors.find? (·.1 == c.key) with
                | some (_, fl) =>
                  as.length == fl.length &&
                  (as.zip fl).all fun (a, sh) => fSafe P cert feat fsh a (repOf P cert feat sh)
                | none => false
              | none => false
            | .obj => as.all (fSafe P cert feat fsh · .obj)
            | _ => false
          | .proj z c i =>
            match repOf P cert feat (fsh.var z) with
            | .nat b => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat (min b natLimit)) target
            | .w8 => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat 256) target
            | .w16 => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat 65536) target
            | .data d =>
              match cert.data? d with
              | some D =>
                match D.ctors.find? (·.1 == c) with
                | some (_, fl) =>
                  match fl[i]? with
                  | some sh => safeCoerceTyped (repOf P cert feat sh) target
                  | none => false
                | none => false
              | none => false
            | .obj => safeCoerceTyped .obj target
            | _ => false
          | .call g as =>
            match P.fun? g with
            | some gfd =>
              let gsh := cert.fn g
              as.length == gfd.params.length &&
              ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
                fSafe P cert feat fsh a (repOf P cert feat (gsh.var gp))) &&
              safeCoerceTyped (repOf P cert feat gsh.ret) target
            | none => false
        rhsOk && fCode P cert feat fsh retR jps k
      | .jp j ps _ b k =>
        let jps' := (j, ps) :: jps
        fCode P cert feat fsh retR jps' b && fCode P cert feat fsh retR jps' k
      | .jmp j as =>
        match jps.lookup j with
        | some ps =>
          as.length == ps.length &&
          (ps.zip as).all fun (p, a) => fSafe P cert feat fsh a (repOf P cert feat (fsh.var p))
        | none => false
      | .case _ alts d =>
        fAlts P cert feat fsh retR jps alts && fOpt P cert feat fsh retR jps d
      | .ret a => fSafe P cert feat fsh a retR
      | .tcall g as =>
        match P.fun? g with
        | some gfd =>
          let gsh := cert.fn g
          as.length == gfd.params.length &&
          ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
            fSafe P cert feat fsh a (repOf P cert feat (gsh.var gp))) &&
          safeCoerceTyped (repOf P cert feat gsh.ret) retR
        | none => false
      | .trap => true)
    (hAlts : ∀ P cert feat fsh retR jps alts, fAlts P cert feat fsh retR jps alts = match alts with
      | [] => true
      | .mk _ b :: rest => fCode P cert feat fsh retR jps b && fAlts P cert feat fsh retR jps rest)
    (hOpt : ∀ P cert feat fsh retR jps d, fOpt P cert feat fsh retR jps d = match d with
      | none => true
      | some c => fCode P cert feat fsh retR jps c) :
    ∀ (d : Option Code) P cert feat fsh retR jps,
      fOpt P cert feat fsh retR jps d = optOverflowFree' P cert feat fsh retR jps d
  | none, P, cert, feat, fsh, retR, jps => by rw [hOpt]; rfl
  | some c, P, cert, feat, fsh, retR, jps => by
    rw [hOpt]
    exact codeOverflowFree_eq_poly_C fCode fAlts fOpt fPrim fSafe hPrim hSafe hCode hAlts hOpt
      c P cert feat fsh retR jps

end

private theorem typedOverflowFree_eq_poly
    (fTop : Program → ShapeCert → Bool)
    (fCode : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → Code → Bool)
    (fAlts : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → List Alt → Bool)
    (fOpt : Program → ShapeCert → Features → FunShapes → Rep → List (JoinId × List Var) → Option Code → Bool)
    (fPrim : Program → ShapeCert → Features → FunShapes → Prim → List Arg → Rep → Bool)
    (fSafe : Program → ShapeCert → Features → FunShapes → Arg → Rep → Bool)
    (fArg : Program → ShapeCert → Features → FunShapes → Arg → Option Rep)
    (fBool : Rep → Bool)
    (fWord : IxCC.Src.Width → Rep)
    (hTop : ∀ P cert, fTop P cert = P.funList.all fun (f, fd) =>
      fCode P cert (scanFeatures P) (cert.fn f) (repOf P cert (scanFeatures P) (cert.fn f).ret) [] fd.body)
    (hCode : ∀ P cert feat fsh retR jps c, fCode P cert feat fsh retR jps c = match c with
      | .bind y r k =>
        let target := repOf P cert feat (fsh.var y)
        let rhsOk : Bool := match r with
          | .arg a => fSafe P cert feat fsh a target
          | .prim op as => fPrim P cert feat fsh op as target
          | .ctor c as =>
            match target with
            | .enum _ => as.isEmpty
            | .data d =>
              match cert.data? d with
              | some D =>
                match D.ctors.find? (·.1 == c.key) with
                | some (_, fl) =>
                  as.length == fl.length &&
                  (as.zip fl).all fun (a, sh) => fSafe P cert feat fsh a (repOf P cert feat sh)
                | none => false
              | none => false
            | .obj => as.all (fSafe P cert feat fsh · .obj)
            | _ => false
          | .proj z c i =>
            match repOf P cert feat (fsh.var z) with
            | .nat b => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat (min b natLimit)) target
            | .w8 => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat 256) target
            | .w16 => P.known.natSucc == some c && i == 0 && safeCoerceTyped (.nat 65536) target
            | .data d =>
              match cert.data? d with
              | some D =>
                match D.ctors.find? (·.1 == c) with
                | some (_, fl) =>
                  match fl[i]? with
                  | some sh => safeCoerceTyped (repOf P cert feat sh) target
                  | none => false
                | none => false
              | none => false
            | .obj => safeCoerceTyped .obj target
            | _ => false
          | .call g as =>
            match P.fun? g with
            | some gfd =>
              let gsh := cert.fn g
              as.length == gfd.params.length &&
              ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
                fSafe P cert feat fsh a (repOf P cert feat (gsh.var gp))) &&
              safeCoerceTyped (repOf P cert feat gsh.ret) target
            | none => false
        rhsOk && fCode P cert feat fsh retR jps k
      | .jp j ps _ b k =>
        let jps' := (j, ps) :: jps
        fCode P cert feat fsh retR jps' b && fCode P cert feat fsh retR jps' k
      | .jmp j as =>
        match jps.lookup j with
        | some ps =>
          as.length == ps.length &&
          (ps.zip as).all fun (p, a) => fSafe P cert feat fsh a (repOf P cert feat (fsh.var p))
        | none => false
      | .case _ alts d =>
        fAlts P cert feat fsh retR jps alts && fOpt P cert feat fsh retR jps d
      | .ret a => fSafe P cert feat fsh a retR
      | .tcall g as =>
        match P.fun? g with
        | some gfd =>
          let gsh := cert.fn g
          as.length == gfd.params.length &&
          ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
            fSafe P cert feat fsh a (repOf P cert feat (gsh.var gp))) &&
          safeCoerceTyped (repOf P cert feat gsh.ret) retR
        | none => false
      | .trap => true)
    (hAlts : ∀ P cert feat fsh retR jps alts, fAlts P cert feat fsh retR jps alts = match alts with
      | [] => true
      | .mk _ b :: rest => fCode P cert feat fsh retR jps b && fAlts P cert feat fsh retR jps rest)
    (hOpt : ∀ P cert feat fsh retR jps d, fOpt P cert feat fsh retR jps d = match d with
      | none => true
      | some c => fCode P cert feat fsh retR jps c)
    (hPrim : ∀ P cert feat fsh op as target, fPrim P cert feat fsh op as target = match op with
      | .natPred =>
        match as with
        | [a] =>
          match fArg P cert feat fsh a with
          | some ra => ra.isFieldNat && safeCoerceTyped (.nat ra.fieldBound) target
          | none => false
        | _ => false
      | .natAdd =>
        match as with
        | [a, b] =>
          match fArg P cert feat fsh a, fArg P cert feat fsh b with
          | some ra, some rb =>
            ra.isFieldNat && rb.isFieldNat &&
            ((ra.fieldBound + rb.fieldBound ≤ natLimit &&
                safeCoerceTyped (.nat (ra.fieldBound + rb.fieldBound)) target) ||
             ((isLitNat 0 a || isLitNat 0 b) &&
                safeCoerceTyped (.nat (max ra.fieldBound rb.fieldBound)) target))
          | _, _ => false
        | _ => false
      | .natMul =>
        match as with
        | [a, b] =>
          match fArg P cert feat fsh a, fArg P cert feat fsh b with
          | some ra, some rb =>
            ra.isFieldNat && rb.isFieldNat &&
            ((ra.fieldBound * rb.fieldBound ≤ natLimit &&
                safeCoerceTyped (.nat (ra.fieldBound * rb.fieldBound)) target) ||
             ((isLitNat 0 a || isLitNat 0 b) && safeCoerceTyped (.nat 1) target) ||
             (isLitNat 1 a && safeCoerceTyped (.nat rb.fieldBound) target) ||
             (isLitNat 1 b && safeCoerceTyped (.nat ra.fieldBound) target))
          | _, _ => false
        | _ => false
      | .natSub | .natDiv | .natShr =>
        match as with
        | [a, b] =>
          match fArg P cert feat fsh a, fArg P cert feat fsh b with
          | some ra, some rb =>
            ra.isFieldNat && rb.isFieldNat && safeCoerceTyped (.nat ra.fieldBound) target
          | _, _ => false
        | _ => false
      | .natMod =>
        match as with
        | [a, b] =>
          match fArg P cert feat fsh a, fArg P cert feat fsh b with
          | some ra, some rb =>
            let outB := match b with
              | .lit (.nat m) => if m > 0 then min ra.fieldBound m else ra.fieldBound
              | _ => ra.fieldBound
            ra.isFieldNat && rb.isFieldNat && safeCoerceTyped (.nat outB) target
          | _, _ => false
        | _ => false
      | .natGcd =>
        match as with
        | [a, b] =>
          match fArg P cert feat fsh a, fArg P cert feat fsh b with
          | some ra, some rb =>
            ra.isFieldNat && rb.isFieldNat &&
            safeCoerceTyped (.nat (max ra.fieldBound rb.fieldBound)) target
          | _, _ => false
        | _ => false
      | .natLand | .natLor | .natXor =>
        match as with
        | [a, b] =>
          match fArg P cert feat fsh a, fArg P cert feat fsh b with
          | some ra, some rb =>
            let outB := if ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then 256 else natLimit
            ra.isFieldNat && rb.isFieldNat && safeCoerceTyped (.nat outB) target
          | _, _ => false
        | _ => false
      | .natPow =>
        match as with
        | [a, b] =>
          match fArg P cert feat fsh a, fArg P cert feat fsh b with
          | some ra, some rb =>
            ra.isFieldNat && rb.isFieldNat &&
            ((isLitNat 0 b && safeCoerceTyped (.nat 2) target) ||
             (isLitNat 1 b && safeCoerceTyped (.nat ra.fieldBound) target) ||
             (isLitNat 0 a && safeCoerceTyped (.nat 2) target) ||
             (isLitNat 1 a && safeCoerceTyped (.nat 2) target))
          | _, _ => false
        | _ => false
      | .natShl =>
        match as with
        | [a, b] =>
          match fArg P cert feat fsh a, fArg P cert feat fsh b with
          | some ra, some rb =>
            ra.isFieldNat && rb.isFieldNat &&
            ((isLitNat 0 a && safeCoerceTyped (.nat 1) target) ||
             (isLitNat 0 b && safeCoerceTyped (.nat ra.fieldBound) target) ||
             match b with
             | .lit (.nat k) =>
               k < 56 && ra.fieldBound * (2 ^ k) ≤ natLimit &&
               safeCoerceTyped (.nat (ra.fieldBound * (2 ^ k))) target
             | _ => false)
          | _, _ => false
        | _ => false
      | .natBeq | .natBle | .natBlt =>
        match as with
        | [a, b] =>
          fBool target &&
          let hasW64 :=
            (match a with | .var x => repOf P cert feat (fsh.var x) == .w64 | _ => false) ||
            (match b with | .var x => repOf P cert feat (fsh.var x) == .w64 | _ => false)
          if hasW64 then
            fSafe P cert feat fsh a .w64 && fSafe P cert feat fsh b .w64
          else
            match fArg P cert feat fsh a, fArg P cert feat fsh b with
            | some ra, some rb => ra.isFieldNat && rb.isFieldNat
            | _, _ => false
        | _ => false
      | .word w wop =>
        let wr := fWord w
        match wop, as with
        | .ofNat, [a] =>
          let argOk := match a with
            | .lit (.nat _) => true
            | _ =>
              match fArg P cert feat fsh a with
              | some ra =>
                match w with
                | .w8 | .w16 => ra.isFieldNat
                | .w32 | .w64 => ra.isFieldNat || ra == .w32 || ra == .w64
              | none => false
          argOk && safeCoerceTyped wr target
        | .toNat, [a] =>
          fSafe P cert feat fsh a wr &&
          (match w with
           | .w64 => target == .w64
           | _ => safeCoerceTyped wr target)
        | .convert w', [a] =>
          fSafe P cert feat fsh a wr && safeCoerceTyped (fWord w') target
        | _, _ =>
          as.all (fSafe P cert feat fsh · wr) &&
          (if wop.isDecision then fBool target else safeCoerceTyped wr target)
      | .arr _ => false)
    (hSafe : ∀ P cert feat fsh a target, fSafe P cert feat fsh a target = match a, target with
      | .lit (.nat n), .w64 => decide (n < 2 ^ 64)
      | _, _ =>
        match fArg P cert feat fsh a with
        | some ra => safeCoerceTyped ra target
        | none => false)
    (hArg : ∀ P cert feat fsh a, fArg P cert feat fsh a = argRep?' P cert feat fsh a)
    (hBool : ∀ t, fBool t = isBoolTarget' t)
    (hWord : ∀ w, fWord w = wordRepOf' w) :
    ∀ P cert, fTop P cert = P.funList.all fun (f, fd) =>
      codeOverflowFree' P cert (scanFeatures P) (cert.fn f)
        (repOf P cert (scanFeatures P) (cert.fn f).ret) [] fd.body := by
  have hSafeEq : ∀ P cert feat fsh a t, fSafe P cert feat fsh a t = safeArgFor' P cert feat fsh a t := by
    intro P cert feat fsh a t
    rw [hSafe]; unfold safeArgFor'
    cases a with
    | var _ => cases t <;> simp [hArg]
    | erased => cases t <;> simp [hArg]
    | lit l => cases l <;> cases t <;> simp [hArg]
  have hPrimEq : ∀ P cert feat fsh op as t,
      fPrim P cert feat fsh op as t = primOverflowFree' P cert feat fsh op as t := by
    intro P cert feat fsh op as t
    rw [hPrim]; unfold primOverflowFree'
    cases op with
    | natPred | natAdd | natMul | natSub | natDiv | natShr | natMod | natGcd
    | natLand | natLor | natXor | natPow | natShl | arr _ =>
      cases as with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => simp only [hArg]
        | cons b rest2 =>
          cases rest2 <;> simp only [hArg]
    | natBeq | natBle | natBlt =>
      cases as with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest2 =>
          cases rest2 with
          | nil => simp only [hBool, hSafeEq, hArg]
          | cons _ _ => rfl
    | word w wop =>
      cases wop <;> cases as with
      | nil => simp only [hWord, hBool, hSafeEq]
      | cons a rest =>
        cases rest <;> simp only [hWord, hBool, hSafeEq, hArg]
  intro P cert
  rw [hTop]
  apply congrArg (List.all P.funList)
  funext ⟨f, fd⟩
  exact codeOverflowFree_eq_poly_C fCode fAlts fOpt fPrim fSafe hPrimEq hSafeEq hCode hAlts hOpt
    fd.body P cert (scanFeatures P) (cert.fn f) (repOf P cert (scanFeatures P) (cert.fn f).ret) []

private theorem typedOverflowFree_fun {P : Program} {cert : ShapeCert}
    (hof : TypedLower.typedOverflowFree P cert = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    codeOverflowFree' P cert (scanFeatures P) (cert.fn f)
      (repOf P cert (scanFeatures P) (cert.fn f).ret) [] fd.body = true := by
  have heq : TypedLower.typedOverflowFree P cert =
      P.funList.all fun (f, fd) =>
        codeOverflowFree' P cert (scanFeatures P) (cert.fn f)
          (repOf P cert (scanFeatures P) (cert.fn f).ret) [] fd.body :=
    typedOverflowFree_eq_poly TypedLower.typedOverflowFree _ _ _ _ _ _ _ _
      (fun _ _ => rfl)
      (fun _ _ _ _ _ _ c => by cases c with | bind _ r _ => cases r <;> rfl | _ => rfl)
      (fun _ _ _ _ _ _ alts => by cases alts with | nil => rfl | cons a _ => cases a; rfl)
      (fun _ _ _ _ _ _ d => by cases d <;> rfl)
      (fun _ _ _ _ op _ _ => by cases op with | word _ wop => cases wop <;> rfl | _ => rfl)
      (fun _ _ _ _ a t => by cases a with | lit l => cases l <;> cases t <;> rfl | _ => cases t <;> rfl)
      (fun _ _ _ _ a => by cases a with | lit l => cases l <;> rfl | _ => rfl)
      (fun t => by cases t <;> rfl)
      (fun w => by cases w <;> rfl)
      P cert
  rw [heq] at hof
  exact List.all_eq_true.mp hof (f, fd) (funList_mem_of_fun? hfun hsz)

private theorem typedNoArrPrims_fun {P : Program}
    (hna : TypedLower.typedNoArrPrims P = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    codeNoArrPrims fd.body = true :=
  List.all_eq_true.mp hna (f, fd) (funList_mem_of_fun? hfun hsz)

/-! #### Argument & RHS 56-Bit Bound Preservation -/

private theorem argWithinLimit_of_safeArgFor {P : Program} {cert : ShapeCert} {feat : Features}
    {fsh : FunShapes} {ρ : Env} {a : Arg} {target : Rep} {v : Fir.Val}
    (hρ : EnvWithinLimit ρ)
    (hne : target ≠ .w64)
    (hsafe : safeArgFor' P cert feat fsh a target = true)
    (hev : a.eval ρ = some v) :
    ValWithinLimit v := by
  cases a with
  | var x => exact hρ x v hev
  | erased => simp only [Arg.eval, Option.some.injEq] at hev; subst hev; exact .erased
  | lit l =>
    cases l with
    | str s => simp only [Arg.eval, Option.some.injEq] at hev; subst hev; exact .str s
    | nat n =>
      simp only [Arg.eval, Option.some.injEq] at hev; subst hev
      unfold safeArgFor' at hsafe
      cases target with
      | w64 => exact absurd rfl hne
      | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
        by_cases hlt : n < natLimit
        · exact .nat hlt
        · simp [argRep?', hlt] at hsafe

private theorem argFieldBound_of_argRep {P : Program} {cert : ShapeCert} {feat : Features}
    {fsh : FunShapes} {ρ : Env} {a : Arg} {ra : Rep} {n : Nat}
    (hEnvOk : EnvOk cert dummyEnc fsh ρ)
    (hρ : EnvWithinLimit ρ)
    (hrep : argRep?' P cert feat fsh a = some ra)
    (hfn : ra.isFieldNat = true)
    (hev : a.eval ρ = some (.lit (.nat n))) :
    n < ra.fieldBound ∧ n < natLimit := by
  cases a with
  | var x =>
    simp only [argRep?', Option.some.injEq] at hrep
    have hlim : ValWithinLimit (.lit (.nat n)) := hρ x (.lit (.nat n)) hev
    cases hlim with
    | nat hlt =>
      have hvok : ValOk cert dummyEnc (fsh.var x) (.lit (.nat n)) := hEnvOk x (.lit (.nat n)) hev
      cases hre : ra with
      | nat b =>
        rw [hre] at hrep
        exact ⟨valOk_nat_bound hrep hvok hlt, hlt⟩
      | w8 =>
        rw [hre] at hrep
        obtain ⟨m, hm, heq⟩ := valOk_w8_bound hrep hvok
        cases heq
        exact ⟨hm, hlt⟩
      | w16 =>
        rw [hre] at hrep
        obtain ⟨m, hm, heq⟩ := valOk_w16_bound hrep hvok
        cases heq
        exact ⟨hm, hlt⟩
      | irr | w32 | w64 | «enum» _ | data _ | obj => rw [hre] at hfn; cases hfn
  | lit l =>
    cases l with
    | str _ => simp [Arg.eval] at hev
    | nat m =>
      simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at hev
      subst hev
      simp only [argRep?'] at hrep
      split at hrep
      · next hlt =>
        simp only [Option.some.injEq] at hrep
        rw [← hrep]
        simp only [Rep.fieldBound]
        exact ⟨by omega, hlt⟩
      · cases hrep
  | erased => simp [Arg.eval] at hev

private theorem isLitNat_eval_eq {ρ : Env} {k n : Nat} {a : Arg}
    (hlit : isLitNat k a = true) (hev : a.eval ρ = some (.lit (.nat n))) : n = k := by
  cases a with
  | lit l =>
    cases l with
    | nat m =>
      simp only [isLitNat, beq_iff_eq] at hlit
      simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at hev
      omega
    | str _ => simp [isLitNat] at hlit
  | var _ | erased => simp [isLitNat] at hlit

private theorem evalArgs_valWithinLimit_of_safe {P : Program} {cert : ShapeCert} {feat : Features}
    {fsh : FunShapes} {ρ : Env} (hρ : EnvWithinLimit ρ) :
    ∀ {rs : List Rep} {as : List Arg} {vs : List Fir.Val},
      as.length = rs.length →
      (∀ r ∈ rs, isNatCoreRep r = true) →
      (∀ p ∈ rs.zip as, safeArgFor' P cert feat fsh p.2 p.1 = true) →
      evalArgs ρ as = some vs →
      ∀ v ∈ vs, ValWithinLimit v
  | [], [], _, _, _, _, hev, _, hm => by
    simp only [evalArgs, Option.some.injEq] at hev; subst hev; cases hm
  | r :: rt, a :: at_, vs, hlen, hcore, hsafe, hev, u, hm => by
    simp only [evalArgs] at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some v0 =>
      cases htl : evalArgs ρ at_ with
      | none => simp [ha, htl] at hev
      | some vt =>
        simp only [ha, htl, Option.some.injEq] at hev
        subst hev
        rcases List.mem_cons.mp hm with rfl | hmem
        · have hrc := hcore r List.mem_cons_self
          have hne : r ≠ .w64 := fun heq => by subst heq; cases hrc
          exact argWithinLimit_of_safeArgFor hρ hne (hsafe (r, a) List.mem_cons_self) ha
        · exact evalArgs_valWithinLimit_of_safe hρ (Nat.succ.inj hlen)
            (fun r' hr' => hcore r' (List.mem_cons_of_mem _ hr'))
            (fun p hp => hsafe p (List.mem_cons_of_mem _ hp)) htl u hmem

private theorem evalArgs_valWithinLimit_of_allObj {P : Program} {cert : ShapeCert} {feat : Features}
    {fsh : FunShapes} {ρ : Env} (hρ : EnvWithinLimit ρ) :
    ∀ {as : List Arg} {vs : List Fir.Val},
      (∀ a ∈ as, safeArgFor' P cert feat fsh a .obj = true) →
      evalArgs ρ as = some vs →
      ∀ v ∈ vs, ValWithinLimit v
  | [], _, _, hev, _, hm => by
    simp only [evalArgs, Option.some.injEq] at hev; subst hev; cases hm
  | a :: at_, vs, hsafe, hev, u, hm => by
    simp only [evalArgs] at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some v0 =>
      cases htl : evalArgs ρ at_ with
      | none => simp [ha, htl] at hev
      | some vt =>
        simp only [ha, htl, Option.some.injEq] at hev
        subst hev
        rcases List.mem_cons.mp hm with rfl | hmem
        · exact argWithinLimit_of_safeArgFor hρ (by intro h; cases h) (hsafe a List.mem_cons_self) ha
        · exact evalArgs_valWithinLimit_of_allObj hρ
            (fun a' ha' => hsafe a' (List.mem_cons_of_mem _ ha')) htl u hmem

private theorem boolVal_valWithinLimit {P : Program} {b : Bool} {v : Fir.Val}
    (h : boolVal P b = some v) : ValWithinLimit v := by
  unfold boolVal at h
  cases hk : (if b then P.known.boolTrue else P.known.boolFalse) with
  | none => simp [hk] at h
  | some c =>
    simp only [hk] at h
    cases hc : P.ctorInfo? c with
    | none => simp [hc] at h
    | some ci =>
      simp only [hc, Option.map_some, Option.some.injEq] at h
      subst h; exact .ctor ci (fun _ hm => by cases hm)

private theorem evalArgs_pair_nat_inv {ρ : Env} {a b : Arg} {vs : List Fir.Val} {ns : List Nat}
    (hvs : evalArgs ρ [a, b] = some vs) (hns : natArgs vs = some ns) :
    ∃ na nb, a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧ ns = [na, nb] := by
  simp only [evalArgs] at hvs
  cases ha : a.eval ρ with
  | none => simp [ha] at hvs
  | some va =>
    cases hb : b.eval ρ with
    | none => simp [ha, hb] at hvs
    | some vb =>
      simp only [ha, hb, Option.some.injEq] at hvs
      subst hvs
      cases va with
      | ctor _ _ | erased => simp [natArgs] at hns
      | lit la =>
        cases la with
        | str _ => simp [natArgs] at hns
        | nat na =>
          cases vb with
          | ctor _ _ | erased => simp [natArgs] at hns
          | lit lb =>
            cases lb with
            | str _ => simp [natArgs] at hns
            | nat nb =>
              simp only [natArgs, Option.map_some, Option.some.injEq] at hns
              exact ⟨na, nb, rfl, rfl, hns.symm⟩

private theorem evalPrim_valWithinLimit_of_overflowFree {P : Program} {cert : ShapeCert} {feat : Features}
    {fsh : FunShapes} {ρ : Env} {op : Prim} {as : List Arg} {target : Rep} {v : Fir.Val}
    (hEnvOk : EnvOk cert dummyEnc fsh ρ)
    (hρ : EnvWithinLimit ρ)
    (hnoW : op.isWord = false)
    (hnoA : op.isArr = false)
    (hof : primOverflowFree' P cert feat fsh op as target = true)
    (hev : evalRhs P ρ (.prim op as) = .ok v) :
    ValWithinLimit v := by
  simp only [evalRhs] at hev
  cases hvs : evalArgs ρ as with
  | none => simp [hvs] at hev
  | some vs =>
    simp only [hvs, primResult] at hev
    cases hns : natArgs vs with
    | none =>
      simp only [hns, Fir.arrResult_of_not_arr hnoA] at hev; cases hev
    | some ns =>
      simp only [hns] at hev
      cases op with
      | word _ _ => cases hnoW
      | arr _ => cases hnoA
      | natBeq | natBle | natBlt =>
        cases ns with
        | nil => simp [Prim.sem, Fir.arrResult_of_not_arr hnoA] at hev
        | cons a r1 =>
          cases r1 with
          | nil => simp [Prim.sem, Fir.arrResult_of_not_arr hnoA] at hev
          | cons b r2 =>
            cases r2 with
            | cons _ _ => simp [Prim.sem, Fir.arrResult_of_not_arr hnoA] at hev
            | nil =>
              simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hev
              exact boolVal_valWithinLimit (Fir.Proof.Shape.ofOption_ok hev)
      | natPred =>
        cases as with
        | nil => cases hof
        | cons a rest =>
          cases rest with
          | cons _ _ => cases hof
          | nil =>
            simp only [primOverflowFree'] at hof
            cases hra : argRep?' P cert feat fsh a with
            | none => simp [hra] at hof
            | some ra =>
              simp only [hra, Bool.and_eq_true] at hof
              simp only [evalArgs] at hvs
              cases ha : a.eval ρ with
              | none => simp [ha] at hvs
              | some va =>
                simp only [ha, Option.some.injEq] at hvs
                subst hvs
                cases va with
                | lit l =>
                  cases l with
                  | nat na =>
                    simp only [natArgs, Option.map_some, Option.some.injEq] at hns
                    subst hns
                    simp only [Prim.sem, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev
                    subst hev
                    obtain ⟨_, hna⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1 ha
                    exact .nat (by omega)
                  | str _ => simp [natArgs] at hns
                | ctor _ _ | erased => simp [natArgs] at hns
      | natAdd =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hof
            obtain ⟨hnaB, hnaL⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1.1 ha
            obtain ⟨hnbB, hnbL⟩ := argFieldBound_of_argRep hEnvOk hρ hrb hof.1.2 hb
            rcases hof.2 with ⟨hsum, _⟩ | ⟨hl0, _⟩
            · exact .nat (by omega)
            · rcases hl0 with hlA | hlB
              · have := isLitNat_eval_eq hlA ha; exact .nat (by omega)
              · have := isLitNat_eval_eq hlB hb; exact .nat (by omega)
      | natSub =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true] at hof
            obtain ⟨_, hnaL⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1.1 ha
            exact .nat (by omega)
      | natMul =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hof
            obtain ⟨hnaB, hnaL⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1.1 ha
            obtain ⟨hnbB, hnbL⟩ := argFieldBound_of_argRep hEnvOk hρ hrb hof.1.2 hb
            rcases hof.2 with ((⟨hprod, _⟩ | ⟨hl0, _⟩) | ⟨hl1A, _⟩) | ⟨hl1B, _⟩
            · have hmulLt : na * nb < ra.fieldBound * rb.fieldBound := by
                by_cases h0 : na = 0
                · subst h0; simp only [Nat.zero_mul]; exact Nat.mul_pos (by omega) (by omega)
                · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left na (Nat.le_of_lt hnbB))
                    (Nat.mul_lt_mul_of_pos_right hnaB (by omega))
              exact .nat (Nat.lt_of_lt_of_le hmulLt hprod)
            · rcases hl0 with hlA | hlB
              · have := isLitNat_eval_eq hlA ha; subst this; exact .nat (by simp; decide)
              · have := isLitNat_eval_eq hlB hb; subst this; exact .nat (by simp; decide)
            · have := isLitNat_eval_eq hl1A ha; subst this; exact .nat (by simpa using hnbL)
            · have := isLitNat_eval_eq hl1B hb; subst this; exact .nat (by simpa using hnaL)
      | natDiv =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true] at hof
            obtain ⟨_, hnaL⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1.1 ha
            split
            · exact .nat (by decide)
            · exact .nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnaL)
      | natMod =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true] at hof
            obtain ⟨_, hnaL⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1.1 ha
            split
            · exact .nat hnaL
            · exact .nat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hnaL)
      | natShr =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true] at hof
            obtain ⟨_, hnaL⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1.1 ha
            split
            · exact .nat (by decide)
            · exact .nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnaL)
      | natGcd =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true] at hof
            obtain ⟨_, hnaL⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1.1 ha
            obtain ⟨_, hnbL⟩ := argFieldBound_of_argRep hEnvOk hρ hrb hof.1.2 hb
            by_cases h0 : na = 0
            · subst h0; exact .nat (by simpa using hnbL)
            · exact .nat (Nat.lt_of_le_of_lt (Nat.gcd_le_left nb (Nat.pos_of_ne_zero h0)) hnaL)
      | natLand =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true] at hof
            obtain ⟨_, hnbL⟩ := argFieldBound_of_argRep hEnvOk hρ hrb hof.1.2 hb
            exact .nat (Nat.and_lt_two_pow na hnbL)
      | natLor =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true] at hof
            obtain ⟨_, hnaL⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1.1 ha
            obtain ⟨_, hnbL⟩ := argFieldBound_of_argRep hEnvOk hρ hrb hof.1.2 hb
            exact .nat (Nat.or_lt_two_pow hnaL hnbL)
      | natXor =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true] at hof
            obtain ⟨_, hnaL⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1.1 ha
            obtain ⟨_, hnbL⟩ := argFieldBound_of_argRep hEnvOk hρ hrb hof.1.2 hb
            exact .nat (Nat.xor_lt_two_pow hnaL hnbL)
      | natPow =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true, Bool.or_eq_true] at hof
            obtain ⟨_, hnaL⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1.1 ha
            rcases hof.2 with ((⟨h0b, _⟩ | ⟨h1b, _⟩) | ⟨h0a, _⟩) | ⟨h1a, _⟩
            · have := isLitNat_eval_eq h0b hb; subst this; exact .nat (by simp; decide)
            · have := isLitNat_eval_eq h1b hb; subst this; exact .nat (by simpa using hnaL)
            · have := isLitNat_eval_eq h0a ha; subst this
              cases nb with
              | zero => exact .nat (by decide)
              | succ _ => exact .nat (by simp [Nat.zero_pow (Nat.succ_pos _)]; decide)
            · have := isLitNat_eval_eq h1a ha; subst this; exact .nat (by simp; decide)
      | natShl =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hof
        obtain ⟨na, nb, ha, hb, rfl⟩ := evalArgs_pair_nat_inv hvs hns
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq] at hev; subst hev
        simp only [primOverflowFree'] at hof
        cases hra : argRep?' P cert feat fsh a with
        | none => simp [hra] at hof
        | some ra =>
          cases hrb : argRep?' P cert feat fsh b with
          | none => simp [hra, hrb] at hof
          | some rb =>
            simp only [hra, hrb, Bool.and_eq_true, Bool.or_eq_true] at hof
            obtain ⟨hnaB, hnaL⟩ := argFieldBound_of_argRep hEnvOk hρ hra hof.1.1 ha
            rcases hof.2 with (⟨h0a, _⟩ | ⟨h0b, _⟩) | hlitB
            · have := isLitNat_eval_eq h0a ha; subst this; exact .nat (by simp; decide)
            · have := isLitNat_eval_eq h0b hb; subst this; exact .nat (by simpa using hnaL)
            · cases b with
              | var _ | erased => cases hlitB
              | lit lb' =>
                cases lb' with
                | str _ => cases hlitB
                | nat kb =>
                  simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at hb
                  subst hb
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlitB
                  have hpowPos : 0 < 2 ^ kb := Nat.pow_pos (by decide)
                  have hlt := Nat.mul_lt_mul_of_pos_right hnaB hpowPos
                  exact .nat (Nat.lt_of_lt_of_le hlt hlitB.1.2)

private theorem evalRhs_valWithinLimit_of_overflowFree {P : Program} {cert : ShapeCert} {feat : Features}
    {fsh : FunShapes} {ρ : Env} {x : Var} {r : Rhs} {kCont : Code} {v : Fir.Val}
    (hdatas : datasNatCoreReps P cert feat = true)
    (hEnvOk : EnvOk cert dummyEnc fsh ρ)
    (hρ : EnvWithinLimit ρ)
    (hnoW : codeNoWordPrims (.bind x r kCont) = true)
    (hnoA : codeNoArrPrims (.bind x r kCont) = true)
    (hcore : codeNatCoreReps P cert feat fsh (.bind x r kCont) = true)
    (hof : codeOverflowFree' P cert feat fsh (repOf P cert feat fsh.ret) [] (.bind x r kCont) = true ∨
           ∃ jps, codeOverflowFree' P cert feat fsh (repOf P cert feat fsh.ret) jps (.bind x r kCont) = true)
    (hnotCall : ∀ g as, r ≠ .call g as)
    (hev : evalRhs P ρ r = .ok v) :
    ValWithinLimit v := by
  have hofEx : ∃ jps, codeOverflowFree' P cert feat fsh (repOf P cert feat fsh.ret) jps (.bind x r kCont) = true := by
    rcases hof with h0 | hex
    · exact ⟨[], h0⟩
    · exact hex
  obtain ⟨jps, hof'⟩ := hofEx
  simp only [codeNatCoreReps, Bool.and_eq_true] at hcore
  have htxCore : isNatCoreRep (repOf P cert feat (fsh.var x)) = true := hcore.1
  have htxNeW64 : repOf P cert feat (fsh.var x) ≠ .w64 := fun heq => by rw [heq] at htxCore; cases htxCore
  simp only [codeOverflowFree', Bool.and_eq_true] at hof'
  have hrhsOf := hof'.1
  cases r with
  | call g as => exact absurd rfl (hnotCall g as)
  | arg a =>
    exact argWithinLimit_of_safeArgFor hρ htxNeW64 hrhsOf (Fir.Proof.Shape.ofOption_ok hev)
  | proj z c i =>
    simp only [evalRhs] at hev
    cases hρz : ρ.get? z with
    | none => simp [hρz] at hev
    | some vz =>
      simp only [hρz] at hev
      have hvzLim : ValWithinLimit vz := hρ z vz hρz
      cases has : vz.asCtor P.known with
      | none => simp [has] at hev
      | some ckfs =>
        rcases ckfs with ⟨ck, fs⟩
        simp only [has] at hev
        split at hev
        · have hget : fs[i]? = some v := Fir.Proof.Shape.ofOption_ok hev
          cases vz with
          | ctor c0 fs0 =>
            simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
            obtain ⟨_, rfl⟩ := has
            cases hvzLim with
            | ctor _ hf => exact hf v (List.mem_of_getElem? hget)
          | lit l =>
            cases l with
            | str _ => simp [Fir.Val.asCtor] at has
            | nat n =>
              cases n with
              | zero =>
                simp only [Fir.Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at has
                obtain ⟨_, _, _, rfl⟩ := has
                simp at hget
              | succ m =>
                simp only [Fir.Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at has
                obtain ⟨_, _, _, rfl⟩ := has
                cases i with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                  subst hget
                  cases hvzLim with
                  | nat hlt => exact .nat (by omega)
                | succ _ => simp at hget
          | erased => simp [Fir.Val.asCtor] at has
        · cases hev
  | ctor c as =>
    simp only [evalRhs] at hev
    cases hvs : evalArgs ρ as with
    | none => simp [hvs] at hev
    | some vs =>
      simp only [hvs] at hev
      split at hev
      · simp only [Sem.Result.ok.injEq] at hev
        subst hev
        apply ValWithinLimit.ctor
        cases ht : repOf P cert feat (fsh.var x) with
        | «enum» _ =>
          rw [ht] at hrhsOf
          cases as with
          | nil =>
            simp only [evalArgs, Option.some.injEq] at hvs; subst hvs
            intro _ hm; cases hm
          | cons _ _ => simp at hrhsOf
        | obj =>
          rw [ht] at hrhsOf
          exact evalArgs_valWithinLimit_of_allObj hρ (List.all_eq_true.mp hrhsOf) hvs
        | data d =>
          rw [ht] at hrhsOf
          cases hcd : cert.data? d with
          | none => simp [hcd] at hrhsOf
          | some D =>
            simp only [hcd] at hrhsOf
            cases hfind : D.ctors.find? (·.1 == c.key) with
            | none => simp [hfind] at hrhsOf
            | some cfl =>
              rcases cfl with ⟨ck, fl⟩
              simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hrhsOf
              obtain ⟨hlen, hall⟩ := hrhsOf
              have hflMem : (ck, fl) ∈ D.ctors := List.mem_of_find?_eq_some hfind
              have hDMem : D ∈ cert.datas := List.mem_of_getElem? (by simpa [ShapeCert.data?] using hcd)
              have hflCore : ∀ sh ∈ fl, isNatCoreRep (repOf P cert feat sh) = true := by
                intro sh hsh
                have hdAll := List.all_eq_true.mp hdatas D hDMem
                exact List.all_eq_true.mp (List.all_eq_true.mp hdAll (ck, fl) hflMem) sh hsh
              have hrsCore : ∀ r ∈ fl.map (repOf P cert feat), isNatCoreRep r = true := by
                intro r hr; obtain ⟨sh, hsh, rfl⟩ := List.mem_map.mp hr; exact hflCore sh hsh
              have hsafeZip : ∀ p ∈ (fl.map (repOf P cert feat)).zip as,
                  safeArgFor' P cert feat fsh p.2 p.1 = true := by
                intro p hp
                obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hp
                have hiFl : idx < fl.length := by simp [List.length_zip, hlen] at hidx; exact hidx
                have hiAs : idx < as.length := by omega
                have hpEq : p = (repOf P cert feat fl[idx], as[idx]) := by
                  rw [← hget]; simp [List.getElem_zip]
                rw [hpEq]
                have hmemAZ : (as[idx], fl[idx]) ∈ as.zip fl := by
                  have hiz : idx < (as.zip fl).length := by simp [List.length_zip, hiAs, hiFl]
                  simpa [List.getElem_zip] using List.getElem_mem hiz
                exact List.all_eq_true.mp hall (as[idx], fl[idx]) hmemAZ
              exact evalArgs_valWithinLimit_of_safe hρ (by simp [hlen]) hrsCore hsafeZip hvs
        | irr | nat _ | w8 | w16 | w32 | w64 => rw [ht] at hrhsOf; cases hrhsOf
      · cases hev
  | prim op as =>
    have hnoWOp : op.isWord = false := by
      simp only [codeNoWordPrims, Bool.and_eq_true, Bool.not_eq_true'] at hnoW; exact hnoW.1
    have hnoAOp : op.isArr = false := by
      cases op <;> first | rfl | simp [codeNoArrPrims] at hnoA
    exact evalPrim_valWithinLimit_of_overflowFree hEnvOk hρ hnoWOp hnoAOp hrhsOf hev

/-! #### Call-Range Extraction from `TypedLower.lowerProgram` & Whole-Program Discharge -/

mutual

private def codeCallsInRange (n : Nat) : Code → Bool
  | .bind _ (.call g _) k => decide (g < n) && codeCallsInRange n k
  | .bind _ _ k => codeCallsInRange n k
  | .jp _ _ _ b k => codeCallsInRange n b && codeCallsInRange n k
  | .case _ alts d => altsCallsInRange n alts && optCallsInRange n d
  | .tcall g _ => decide (g < n)
  | .jmp .. | .ret _ | .trap => true

private def altsCallsInRange (n : Nat) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeCallsInRange n b && altsCallsInRange n rest

private def optCallsInRange (n : Nat) : Option Code → Bool
  | none => true
  | some c => codeCallsInRange n c

end

mutual

private theorem tCodeE_callsInRange {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep} :
    ∀ {vm jenv nz offs loaded} {c : Code} {st st' e},
      tCodeE cx fid fsh retR vm jenv nz offs loaded c st = .ok (e, st') →
      codeCallsInRange cx.P.size c = true
  | vm, jenv, nz, offs, loaded, .bind x rhs k, st, st', e, h => by
    unfold tCodeE at h
    obtain ⟨_, _, _, _, _, h⟩ := markRep_step_inv_fwd h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    cases hpre : preloadProj? cx vm loaded x rhs k with
    | none =>
      simp only [hpre] at h
      obtain ⟨⟨re, xOff?⟩, sB, hrhs, hrest⟩ := tBind_ok_inv h
      obtain ⟨_, hrest⟩ := tFreshLocal_step_inv_fwd hrest (fun _ => rfl)
      obtain ⟨ke, sD, hk, _⟩ := tBind_ok_inv hrest
      have hkOk := tCodeE_callsInRange hk
      cases rhs with
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ => exact hkOk
      | call g as =>
        simp only [codeCallsInRange, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, hkOk⟩
        unfold tRhsE at hrhs
        cases hfun : cx.P.fun? g with
        | none => simp only [hfun] at hrhs; exact False.elim (tLift_throw_elim hrhs (fun _ _ => rfl))
        | some gd =>
          simp only [hfun] at hrhs
          by_cases hsz : g < cx.P.size
          · exact hsz
          · simp only [hsz, ↓reduceIte] at hrhs
            obtain ⟨_, _, h1, _⟩ := tBind_ok_inv hrhs
            exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
    | some znd =>
      rcases znd with ⟨z, nm, dZ⟩
      simp only [hpre] at h
      obtain ⟨_, h⟩ := tFreshLocal_step_inv_fwd h (fun _ => rfl)
      obtain ⟨⟨re, xOff?⟩, sB, hrhs, hrest⟩ := tBind_ok_inv h
      obtain ⟨_, hrest⟩ := tFreshLocal_step_inv_fwd hrest (fun _ => rfl)
      obtain ⟨ke, sD, hk, _⟩ := tBind_ok_inv hrest
      have hkOk := tCodeE_callsInRange hk
      cases rhs with
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ => exact hkOk
      | call g as => simp [preloadProj?] at hpre
  | vm, jenv, nz, offs, loaded, .jp j ps isRec b k, st, st', e, h => by
    unfold tCodeE at h
    obtain ⟨_, h⟩ := tFreshJp_step_inv_fwd h (fun _ => rfl)
    obtain ⟨_, _, _, _, _, h⟩ := forIn_markRep_step_inv_fwd (g := Prod.snd) h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    obtain ⟨_, _, _, _, _, h⟩ := forIn_markRep_step_inv_fwd (g := id) h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    obtain ⟨_, _, _, _, _, h⟩ := markRep_step_inv_fwd h
      (fun _ => rfl) (fun _ => rfl)
      (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    obtain ⟨_, h⟩ := tFreshLocals_step_inv_fwd h (fun _ => rfl) (fun _ _ => rfl)
    obtain ⟨_, _, hbody, h⟩ := tBind_ok_inv h
    obtain ⟨_, h⟩ := tEmitLifted_step_inv_fwd h (fun _ _ => rfl)
    simp only [codeCallsInRange, Bool.and_eq_true]
    exact ⟨tCodeE_callsInRange hbody, tCodeE_callsInRange h⟩
  | _, _, _, _, _, .jmp _ _, _, _, _, _ => rfl
  | vm, jenv, nz, offs, loaded, .case x alts dOpt, st, st', e, h => by
    unfold tCodeE at h
    cases hlook : vm.lookup x with
    | none => simp only [hlook] at h; exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hlook] at h
      simp only [codeCallsInRange, Bool.and_eq_true]
      cases rx with
      | data did =>
        by_cases hptr : dataIsPtr cx.P cx.cert cx.feat did = true
        · simp only [hptr, ↓reduceIte] at h
          cases hld : lookupLoaded loaded x did with
          | some p =>
            simp only [hld] at h
            obtain ⟨_, _, halts, h⟩ := tBind_ok_inv h
            obtain ⟨_, _, hdOpt, _⟩ := tBind_ok_inv h
            exact ⟨tAltsE_callsInRange halts, tOptE_callsInRange hdOpt⟩
          | none =>
            simp only [hld] at h
            obtain ⟨_, h⟩ := tFreshLocal_step_inv_fwd h (fun _ => rfl)
            obtain ⟨_, _, halts, h⟩ := tBind_ok_inv h
            obtain ⟨_, _, hdOpt, _⟩ := tBind_ok_inv h
            exact ⟨tAltsE_callsInRange halts, tOptE_callsInRange hdOpt⟩
        · have hptrf : dataIsPtr cx.P cx.cert cx.feat did = false := Bool.eq_false_iff.mpr hptr
          simp only [hptrf, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, halts, h⟩ := tBind_ok_inv h
          obtain ⟨_, _, hdOpt, _⟩ := tBind_ok_inv h
          exact ⟨tAltsE_callsInRange halts, tOptE_callsInRange hdOpt⟩
      | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
        obtain ⟨_, _, halts, h⟩ := tBind_ok_inv h
        obtain ⟨_, _, hdOpt, _⟩ := tBind_ok_inv h
        exact ⟨tAltsE_callsInRange halts, tOptE_callsInRange hdOpt⟩
  | _, _, _, _, _, .ret _, _, _, _, _ => rfl
  | _, _, _, _, _, .tcall g as, _, _, _, h => by
    unfold tCodeE at h
    simp only [codeCallsInRange, decide_eq_true_eq]
    cases hfun : cx.P.fun? g with
    | none => simp only [hfun] at h; exact False.elim (tLift_throw_elim h (fun _ _ => rfl))
    | some gd =>
      simp only [hfun] at h
      by_cases hsz : g < cx.P.size
      · exact hsz
      · simp only [hsz, ↓reduceIte] at h
        obtain ⟨_, _, h1, _⟩ := tBind_ok_inv h
        exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
  | _, _, _, _, _, .trap, _, _, _, _ => rfl

private theorem tAltsE_callsInRange {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep}
    {vm jenv nz offs loaded x rx} :
    ∀ {alts : List Alt} {st st' altEs},
      tAltsE cx fid fsh retR vm jenv nz offs loaded x rx alts st = .ok (altEs, st') →
      altsCallsInRange cx.P.size alts = true
  | [], _, _, _, _ => rfl
  | .mk _ b :: rest, st, st', altEs, h => by
    unfold tAltsE at h
    obtain ⟨_, _, hb, h⟩ := tBind_ok_inv h
    obtain ⟨_, _, hrest, _⟩ := tBind_ok_inv h
    simp only [altsCallsInRange, Bool.and_eq_true]
    exact ⟨tCodeE_callsInRange hb, tAltsE_callsInRange hrest⟩

private theorem tOptE_callsInRange {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep}
    {vm jenv nz offs loaded} :
    ∀ {dOpt : Option Code} {st st' dE},
      tOptE cx fid fsh retR vm jenv nz offs loaded dOpt st = .ok (dE, st') →
      optCallsInRange cx.P.size dOpt = true
  | none, _, _, _, _ => rfl
  | some c, st, st', dE, h => by
    unfold tOptE at h
    obtain ⟨_, _, hc, _⟩ := tBind_ok_inv h
    exact tCodeE_callsInRange hc

end

private theorem callsInRange_of_lowerProgram {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} (hlowered : TypedLower.lowerProgram P cert sched = .ok lp) :
    ∀ f fd, P.fun? f = some fd → f < P.size → codeCallsInRange P.size fd.body = true := by
  intro f fd hfun hsz
  obtain ⟨_, _, _, _, _, _, _, _, hmapFuns, _, _, _, _, _, _⟩ := typedLowerProgram_inv hlowered
  have hmem := funList_mem_of_fun? hfun hsz
  obtain ⟨_, _, _, htfun, _, _⟩ := mapM_tFunE_mem_inv hmapFuns hmem
  obtain ⟨_, _, _, _, _, _, _, hcode, _, _, _⟩ := tFunE_spec htfun
  exact tCodeE_callsInRange hcode

/-! #### Whole-Program Induction Discharging `FirEvalWithinLimit` & `FirEvalCallWithinLimit` -/

private def JpsCore (P : Program) (cert : ShapeCert) (feat : Features)
    (fsh : FunShapes) (jps : List (JoinId × List Var)) : Prop :=
  ∀ jp ∈ jps, ∀ p ∈ jp.2, isNatCoreRep (repOf P cert feat (fsh.var p)) = true

private inductive JEntriesDomOk (P : Program) (cert : ShapeCert) (feat : Features)
    (fsh : FunShapes) : List Fir.JEntry → Prop where
  | nil : JEntriesDomOk P cert feat fsh []
  | cons {je : Fir.JEntry} {Jrest : List Fir.JEntry}
      (envOk : EnvOk cert dummyEnc fsh je.env)
      (envLim : EnvWithinLimit je.env)
      (pOk : ParamsOk fsh je.params (fsh.join je.id))
      (pCore : ∀ p ∈ je.params, isNatCoreRep (repOf P cert feat (fsh.var p)) = true)
      (bodyOk : CodeOk P cert fsh je.body)
      (noW : codeNoWordPrims je.body = true)
      (noA : codeNoArrPrims je.body = true)
      (inR : codeCallsInRange P.size je.body = true)
      (coreC : codeNatCoreReps P cert feat fsh je.body = true)
      (nfC : codeNarrowFree P cert fsh je.body = true)
      (ofBody : ∃ jpsB, JpsCore P cert feat fsh jpsB ∧
        codeOverflowFree' P cert feat fsh (repOf P cert feat fsh.ret) jpsB je.body = true)
      (tail : JEntriesDomOk P cert feat fsh Jrest) :
      JEntriesDomOk P cert feat fsh (je :: Jrest)

private theorem JEntriesDomOk.lookup {P : Program} {cert : ShapeCert} {feat : Features}
    {fsh : FunShapes} :
    ∀ {J : List Fir.JEntry} {j : JoinId} {je : Fir.JEntry} {rest : List Fir.JEntry},
      JEntriesDomOk P cert feat fsh J →
      lookupJ j J = some (je, rest) →
      je.id = j ∧
      EnvOk cert dummyEnc fsh je.env ∧
      EnvWithinLimit je.env ∧
      ParamsOk fsh je.params (fsh.join j) ∧
      (∀ p ∈ je.params, isNatCoreRep (repOf P cert feat (fsh.var p)) = true) ∧
      CodeOk P cert fsh je.body ∧
      codeNoWordPrims je.body = true ∧
      codeNoArrPrims je.body = true ∧
      codeCallsInRange P.size je.body = true ∧
      codeNatCoreReps P cert feat fsh je.body = true ∧
      codeNarrowFree P cert fsh je.body = true ∧
      (∃ jpsB, JpsCore P cert feat fsh jpsB ∧
        codeOverflowFree' P cert feat fsh (repOf P cert feat fsh.ret) jpsB je.body = true) ∧
      JEntriesDomOk P cert feat fsh rest
  | [], _, _, _, .nil, h => by simp [lookupJ] at h
  | _ :: _, j, je, rest, .cons eOk eLim pOk pCore bOk noW noA inR coreC nfC ofB tl, h => by
    simp only [lookupJ] at h
    split at h
    · next hEq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hEq, eOk, eLim, hEq ▸ pOk, pCore, bOk, noW, noA, inR, coreC, nfC, ofB, tl⟩
    · exact JEntriesDomOk.lookup tl h

private theorem JEntriesDomOk.after {P : Program} {cert : ShapeCert} {feat : Features}
    {fsh : FunShapes} {je : Fir.JEntry} {rest : List Fir.JEntry}
    (eOk : EnvOk cert dummyEnc fsh je.env) (eLim : EnvWithinLimit je.env)
    (pOk : ParamsOk fsh je.params (fsh.join je.id))
    (pCore : ∀ p ∈ je.params, isNatCoreRep (repOf P cert feat (fsh.var p)) = true)
    (bOk : CodeOk P cert fsh je.body) (noW : codeNoWordPrims je.body = true)
    (noA : codeNoArrPrims je.body = true) (inR : codeCallsInRange P.size je.body = true)
    (coreC : codeNatCoreReps P cert feat fsh je.body = true)
    (nfC : codeNarrowFree P cert fsh je.body = true)
    (ofB : ∃ jpsB, JpsCore P cert feat fsh jpsB ∧
      codeOverflowFree' P cert feat fsh (repOf P cert feat fsh.ret) jpsB je.body = true)
    (tl : JEntriesDomOk P cert feat fsh rest) :
    JEntriesDomOk P cert feat fsh (je.after rest) := by
  unfold Fir.JEntry.after
  split
  · exact .cons eOk eLim pOk pCore bOk noW noA inR coreC nfC ofB tl
  · exact tl

private theorem alts_dom_step_fwd {P : Program} {cert : ShapeCert} {feat : Features}
    {fsh : FunShapes} {jps : List (JoinId × List Var)} {k : Nat} {ρ : Env} {J : List Fir.JEntry}
    {ck : CtorKey} {dOpt : Option Code} :
    ∀ {alts : List Alt},
      AltsOk P cert fsh alts →
      OptOk P cert fsh dOpt →
      altsNoWordPrims alts = true →
      optNoWordPrims dOpt = true →
      altsNoArrPrims alts = true →
      optNoArrPrims dOpt = true →
      altsCallsInRange P.size alts = true →
      optCallsInRange P.size dOpt = true →
      altsNatCoreReps P cert feat fsh alts = true →
      optNatCoreReps P cert feat fsh dOpt = true →
      altsNarrowFree P cert fsh alts = true →
      optNarrowFree P cert fsh dOpt = true →
      altsOverflowFree' P cert feat fsh (repOf P cert feat fsh.ret) jps alts = true →
      optOverflowFree' P cert feat fsh (repOf P cert feat fsh.ret) jps dOpt = true →
      (∀ b,
        b.size < Code.altsSize alts + Code.optSize dOpt + 1 →
        CodeOk P cert fsh b →
        codeNoWordPrims b = true →
        codeNoArrPrims b = true →
        codeCallsInRange P.size b = true →
        codeNatCoreReps P cert feat fsh b = true →
        codeNarrowFree P cert fsh b = true →
        codeOverflowFree' P cert feat fsh (repOf P cert feat fsh.ret) jps b = true →
        FirEvalWithinLimit P k ρ J b ∧ (∀ v, Fir.eval P k ρ J b = .ok v → ValWithinLimit v)) →
      FirEvalAltsWithinLimit P k ρ J ck alts dOpt ∧
      (∀ v, Fir.evalAlts P k ρ J ck alts dOpt = .ok v → ValWithinLimit v)
  | [], _, hOptOk, _, hOW, _, hOA, _, hOR, _, hOC, _, hONf, _, hOOf, hstep => by
    rw [FirEvalAltsWithinLimit_nil, Fir.evalAlts_nil]
    cases dOpt with
    | none => exact ⟨trivial, fun _ hv => by cases hv⟩
    | some dCode =>
      cases hOptOk with
      | present hdOk =>
        exact hstep dCode (by simp [Code.altsSize, Code.optSize]) hdOk hOW hOA hOR hOC
          (by simpa only [optNarrowFree] using hONf) hOOf
  | .mk k0 b0 :: rest, hAltsOk, hOptOk, hAW, hOW, hAA, hOA, hAR, hOR, hAC, hOC, hANf, hONf, hAOf, hOOf,
      hstep => by
    cases hAltsOk with
    | cons hbOk hrOk =>
      simp only [altsNoWordPrims, altsNoArrPrims, altsCallsInRange, altsNatCoreReps, altsNarrowFree,
        altsOverflowFree', Bool.and_eq_true] at hAW hAA hAR hAC hANf hAOf
      rw [FirEvalAltsWithinLimit_cons, Fir.evalAlts_cons]
      by_cases hEq : k0 = ck
      · simp only [hEq, ↓reduceIte]
        exact hstep b0 (by simp [Code.altsSize]; omega) hbOk hAW.1 hAA.1 hAR.1 hAC.1 hANf.1 hAOf.1
      · simp only [hEq, ↓reduceIte]
        exact alts_dom_step_fwd hrOk hOptOk hAW.2 hOW hAA.2 hOA hAR.2 hOR hAC.2 hOC hANf.2 hONf hAOf.2 hOOf
          (fun b hbSz => hstep b (by simp [Code.altsSize] at hbSz ⊢; omega))

private def CodeDomAt (P : Program) (cert : ShapeCert) (feat : Features) (k : Nat) : Prop :=
  ∀ (c : Code) (J : List Fir.JEntry) (fsh : FunShapes) (jps : List (JoinId × List Var)) (ρ : Env),
    isNatCoreRep (repOf P cert feat fsh.ret) = true →
    CodeOk P cert fsh c →
    codeNoWordPrims c = true →
    codeNoArrPrims c = true →
    codeCallsInRange P.size c = true →
    codeNatCoreReps P cert feat fsh c = true →
    codeNarrowFree P cert fsh c = true →
    JpsCore P cert feat fsh jps →
    codeOverflowFree' P cert feat fsh (repOf P cert feat fsh.ret) jps c = true →
    EnvOk cert dummyEnc fsh ρ →
    EnvWithinLimit ρ →
    JEntriesDomOk P cert feat fsh J →
    FirEvalWithinLimit P k ρ J c ∧
    (∀ v, Fir.eval P k ρ J c = .ok v → ValWithinLimit v)

private theorem callDom_of_codeDom {P : Program} {cert : ShapeCert}
    (hdom : TypedForwardDom P cert)
    (hcalls : ∀ f fd, P.fun? f = some fd → f < P.size → codeCallsInRange P.size fd.body = true)
    {k : Nat}
    (ihK : ∀ k' < k, CodeDomAt P cert (scanFeatures P) k') :
    ∀ (f : FunId) (fd : Fun) (vs : List Fir.Val),
      P.fun? f = some fd → f < P.size →
      ValsOk cert dummyEnc (cert.fn f).params vs →
      (∀ v ∈ vs, ValWithinLimit v) →
      FirEvalCallWithinLimit P k f vs ∧
      (∀ v, Fir.evalCall P k f vs = .ok v → ValWithinLimit v) := by
  obtain ⟨hnc, hof, _, hna⟩ := hdom
  have hcore := natCoreProgram_coreProgram hnc
  have hchk := coreProgram_checked hcore
  intro f fd vs hfun hsz hvsOk hvsLim
  cases k with
  | zero =>
    constructor
    · rw [FirEvalCallWithinLimit_of]; simp [hfun]
    · intro v hv; rw [Fir.evalCall_of P 0 hfun] at hv; simp [Fir.callFun] at hv
      split at hv <;> simp at hv
  | succ kPred =>
    rw [FirEvalCallWithinLimit_of, Fir.evalCall_of P (kPred + 1) hfun]
    simp only [hfun, Fir.callFun, Sem.later]
    by_cases hlen : vs.length = fd.params.length
    · simp only [hlen, ↓reduceIte]
      obtain ⟨hpsOk, hbodyOk⟩ := hchk.funs f fd hfun
      obtain ⟨_, _, hnoW, hretCore, _, hcodeCore⟩ := coreProgram_funInfo hcore hfun hsz
      have hEnvOk : EnvOk cert dummyEnc (cert.fn f) (Fir.bindAll .leaf (fd.params.map Prod.fst) vs) :=
        Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf (Fir.Proof.Shape.envOk_leaf cert dummyEnc (cert.fn f))
          hpsOk hvsOk
      have hEnvLim : EnvWithinLimit (Fir.bindAll .leaf (fd.params.map Prod.fst) vs) :=
        envWithinLimit_bindAll envWithinLimit_leaf hvsLim
      exact ihK kPred (Nat.lt_succ_self kPred) fd.body [] (cert.fn f) []
        (Fir.bindAll .leaf (fd.params.map Prod.fst) vs)
        hretCore hbodyOk hnoW (typedNoArrPrims_fun hna hfun hsz) (hcalls f fd hfun hsz) hcodeCore
        (coreProgram_codeNarrowFree hcore hfun hsz)
        (fun _ hm => by cases hm) (typedOverflowFree_fun hof hfun hsz)
        hEnvOk hEnvLim .nil
    · simp only [hlen, ↓reduceIte]
      exact ⟨trivial, fun _ h => by cases h⟩

private theorem codeDomAt_of_dom {P : Program} {cert : ShapeCert}
    (hdom : TypedForwardDom P cert)
    (hcalls : ∀ f fd, P.fun? f = some fd → f < P.size → codeCallsInRange P.size fd.body = true) :
    ∀ k : Nat, CodeDomAt P cert (scanFeatures P) k := by
  have hnc := hdom.1
  have hcore := natCoreProgram_coreProgram hnc
  have hchk := coreProgram_checked hcore
  have hwf := hchk.wf
  have hdatas := coreProgram_datasNatCoreReps hcore
  set feat := scanFeatures P
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihK =>
    have hCallK := callDom_of_codeDom hdom hcalls ihK
    have byMeas : ∀ (m : Nat) (c : Code) (J : List Fir.JEntry),
        c.size + Fir.jweight J = m →
        ∀ (fsh : FunShapes) (jps : List (JoinId × List Var)) (ρ : Env),
          isNatCoreRep (repOf P cert feat fsh.ret) = true →
          CodeOk P cert fsh c →
          codeNoWordPrims c = true →
          codeNoArrPrims c = true →
          codeCallsInRange P.size c = true →
          codeNatCoreReps P cert feat fsh c = true →
          codeNarrowFree P cert fsh c = true →
          JpsCore P cert feat fsh jps →
          codeOverflowFree' P cert feat fsh (repOf P cert feat fsh.ret) jps c = true →
          EnvOk cert dummyEnc fsh ρ →
          EnvWithinLimit ρ →
          JEntriesDomOk P cert feat fsh J →
          FirEvalWithinLimit P k ρ J c ∧
          (∀ v, Fir.eval P k ρ J c = .ok v → ValWithinLimit v) := by
      intro m
      induction m using Nat.strongRecOn with
      | _ m ihM =>
        intro c J hmeas fsh jps ρ hretCore hCodeOk hnoW hnoA hinR hcoreC hnf hjpsCore hofC hEnvOk hρ hJOk
        cases c with
        | trap =>
          constructor
          · rw [FirEvalWithinLimit.eq_def]; trivial
          · intro v hv; rw [Fir.eval_trap] at hv; cases hv
        | ret a =>
          constructor
          · rw [FirEvalWithinLimit.eq_def]; trivial
          · intro v hv
            rw [Fir.eval_ret] at hv
            have haEv := Fir.Proof.Shape.ofOption_ok hv
            simp only [codeOverflowFree'] at hofC
            have hneW64 : repOf P cert feat fsh.ret ≠ .w64 := fun heq => by rw [heq] at hretCore; cases hretCore
            exact argWithinLimit_of_safeArgFor hρ hneW64 hofC haEv
        | bind x rhs kCont =>
          cases codeOk_bind_inv_of_narrowFree hCodeOk hnf with
          | intro hrhsOk hkOk =>
            have hkMeas : kCont.size + Fir.jweight J < m := by
              rw [← hmeas]; simp only [Code.size]; omega
            simp only [codeNoWordPrims, codeNatCoreReps, codeOverflowFree', Bool.and_eq_true] at hnoW hcoreC hofC
            have hnoAK : codeNoArrPrims kCont = true := by
              cases rhs with
              | prim op _ =>
                cases op <;> (try simp [codeNoArrPrims] at hnoA)
                all_goals exact hnoA
              | arg _ | ctor _ _ | proj _ _ _ | call _ _ => exact hnoA
            by_cases hcall : ∃ g as, rhs = .call g as
            · obtain ⟨g, as, rfl⟩ := hcall
              simp only [codeCallsInRange, Bool.and_eq_true, decide_eq_true_eq] at hinR
              obtain ⟨hsz, hinRK⟩ := hinR
              rw [FirEvalWithinLimit_bindCall, Fir.eval_bindCall]
              cases hvs : evalArgs ρ as with
              | none =>
                exact ⟨trivial, fun v hv => by simp [Sem.Result.ofOption, Sem.Result.bind] at hv⟩
              | some vs =>
                simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                have hrhsOf := hofC.1
                cases hfun : P.fun? g with
                | none => simp [hfun] at hrhsOf
                | some gd =>
                  simp only [hfun, Bool.and_eq_true, beq_iff_eq] at hrhsOf
                  obtain ⟨⟨hlenA, hallArgs⟩, _⟩ := hrhsOf
                  obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv dummyEnc hrhsOk
                  obtain ⟨_, _, _, _, hgParamCore, _⟩ := coreProgram_funInfo hcore hfun hsz
                  have hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs :=
                    Fir.Proof.Shape.argsSound hEnvOk as (cert.fn g).params vs hArgsOk hvs
                  have hrsCore : ∀ r ∈ ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p)),
                      isNatCoreRep r = true := by
                    intro r hr; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; exact hgParamCore p hp
                  have hsafeZip : ∀ p ∈ (((gd.params.map Prod.fst).map fun gp => repOf P cert feat ((cert.fn g).var gp)).zip as),
                      safeArgFor' P cert feat fsh p.2 p.1 = true := by
                    intro p hp
                    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hp
                    have hiG : idx < gd.params.length := by simp [List.length_zip, hlenA] at hidx; exact hidx
                    have hiGM : idx < (gd.params.map Prod.fst).length := by simp [hiG]
                    have hiA : idx < as.length := by omega
                    have hpEq : p = (repOf P cert feat ((cert.fn g).var (gd.params.map Prod.fst)[idx]), as[idx]) := by
                      rw [← hget]; simp [List.getElem_zip]
                    rw [hpEq]
                    have hmemZ : ((gd.params.map Prod.fst)[idx], as[idx]) ∈ (gd.params.map Prod.fst).zip as := by
                      have hiz : idx < ((gd.params.map Prod.fst).zip as).length := by simp [List.length_zip, hiG, hiA]
                      simpa [List.getElem_zip] using List.getElem_mem hiz
                    exact List.all_eq_true.mp hallArgs _ hmemZ
                  have hvsLim : ∀ v ∈ vs, ValWithinLimit v :=
                    evalArgs_valWithinLimit_of_safe hρ (by simp [hlenA]) hrsCore hsafeZip hvs
                  obtain ⟨hcallLim, hcallVal⟩ := hCallK g gd vs hfun hsz hvsOk hvsLim
                  cases hres : Fir.evalCall P k g vs with
                  | timeout | resource _ | trap | stuck =>
                    exact ⟨⟨hcallLim, trivial⟩, fun v hv => by simp [Sem.Result.bind] at hv⟩
                  | ok v1 =>
                    have hv1Ok : ValOk cert dummyEnc (fsh.var x) v1 :=
                      hRetImp v1 (evalCall_valOk_fwd hchk hsz hvsOk hres)
                    have hv1Lim : ValWithinLimit v1 := hcallVal v1 hres
                    obtain ⟨hkLim, hkVal⟩ := ihM (kCont.size + Fir.jweight J) hkMeas kCont J rfl
                      fsh jps (ρ.insert x v1) hretCore hkOk hnoW.2 hnoAK hinRK hcoreC.2 (codeNarrowFree_bind hnf) hjpsCore hofC.2
                      (Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok) (envWithinLimit_insert hρ hv1Lim) hJOk
                    exact ⟨⟨hcallLim, hkLim⟩, fun v hv => hkVal v (by simpa [Sem.Result.bind] using hv)⟩
            · have hnotCall : ∀ g as, rhs ≠ .call g as := fun g as heq => hcall ⟨g, as, heq⟩
              have hinRK : codeCallsInRange P.size kCont = true := by
                cases rhs with
                | call g as => exact absurd rfl (hnotCall g as)
                | arg _ | ctor _ _ | proj _ _ _ | prim _ _ => exact hinR
              rw [FirEvalWithinLimit_bindRhs P k ρ J x rhs kCont hnotCall,
                  Fir.eval_bindRhs P k ρ J x rhs kCont hnotCall]
              cases hres : evalRhs P ρ rhs with
              | timeout | resource _ | trap | stuck =>
                exact ⟨trivial, fun v hv => by simp [Sem.Result.bind] at hv⟩
              | ok v1 =>
                have hv1Ok : ValOk cert dummyEnc (fsh.var x) v1 :=
                  Fir.Proof.Shape.rhsSound hwf hEnvOk hrhsOk hres
                have hv1Lim : ValWithinLimit v1 :=
                  evalRhs_valWithinLimit_of_overflowFree hdatas hEnvOk hρ
                    (by simp [codeNoWordPrims, hnoW]) hnoA
                    (by simp [codeNatCoreReps, hcoreC])
                    (Or.inr ⟨jps, by simp [codeOverflowFree', hofC]⟩) hnotCall hres
                obtain ⟨hkLim, hkVal⟩ := ihM (kCont.size + Fir.jweight J) hkMeas kCont J rfl
                  fsh jps (ρ.insert x v1) hretCore hkOk hnoW.2 hnoAK hinRK hcoreC.2 (codeNarrowFree_bind hnf) hjpsCore hofC.2
                  (Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok) (envWithinLimit_insert hρ hv1Lim) hJOk
                exact ⟨⟨hv1Lim, hkLim⟩, fun v hv => hkVal v (by simpa [Sem.Result.bind] using hv)⟩
        | jp j ps isRec b kCont =>
          cases hCodeOk with
          | jp hpsOk hbOk hkOk =>
            simp only [codeNoWordPrims, codeNoArrPrims, codeCallsInRange, codeNatCoreReps,
              codeOverflowFree', Bool.and_eq_true] at hnoW hnoA hinR hcoreC hofC
            have hpsCore : ∀ p ∈ ps, isNatCoreRep (repOf P cert feat (fsh.var p)) = true :=
              List.all_eq_true.mp hcoreC.1.1
            have hjpsCore' : JpsCore P cert feat fsh ((j, ps) :: jps) := by
              intro jp hjp
              rcases List.mem_cons.mp hjp with rfl | htl
              · exact hpsCore
              · exact hjpsCore jp htl
            set je : Fir.JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec }
            have hJOk' : JEntriesDomOk P cert feat fsh (je :: J) :=
              .cons hEnvOk hρ hpsOk hpsCore hbOk hnoW.1 hnoA.1 hinR.1 hcoreC.1.2 (codeNarrowFree_jp hnf).1
                ⟨(j, ps) :: jps, hjpsCore', hofC.1⟩ hJOk
            have hkMeas : kCont.size + Fir.jweight (je :: J) < m := by
              rw [← hmeas]
              simp only [Code.size, Fir.jweight, je, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte]
              omega
            rw [FirEvalWithinLimit_jp, Fir.eval_jp]
            exact ihM (kCont.size + Fir.jweight (je :: J)) hkMeas kCont (je :: J) rfl
              fsh ((j, ps) :: jps) ρ hretCore hkOk hnoW.2 hnoA.2 hinR.2 hcoreC.2 (codeNarrowFree_jp hnf).2 hjpsCore' hofC.2
              hEnvOk hρ hJOk'
        | jmp j as =>
          cases hCodeOk with
          | jmp hArgsOk =>
            rw [FirEvalWithinLimit_jmp, Fir.eval_jmp]
            cases hlook : lookupJ j J with
            | none => exact ⟨trivial, fun v hv => by simp [Sem.Result.ofOption, Sem.Result.bind] at hv⟩
            | some jeRest =>
              rcases jeRest with ⟨je, rest⟩
              cases hvs : evalArgs ρ as with
              | none => exact ⟨trivial, fun v hv => by simp [Sem.Result.ofOption, Sem.Result.bind] at hv⟩
              | some vs =>
                simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.jumpTo]
                by_cases hlen : vs.length = je.params.length
                · simp only [hlen, ↓reduceIte]
                  obtain ⟨hjeId, hjeEnvOk, hjeEnvLim, hjePOk, hjePCore, hjeBOk, hjeNoW, hjeNoA,
                    hjeInR, hjeCoreC, hjeNf, ⟨jpsB, hjpsBCore, hofB⟩, hrestOk⟩ := JEntriesDomOk.lookup hJOk hlook
                  have hvsOk : ValsOk cert dummyEnc (fsh.join j) vs :=
                    Fir.Proof.Shape.argsSound hEnvOk as (fsh.join j) vs hArgsOk hvs
                  simp only [codeOverflowFree'] at hofC
                  cases hjl : jps.lookup j with
                  | none => simp [hjl] at hofC
                  | some ps' =>
                    simp only [hjl, Bool.and_eq_true, beq_iff_eq] at hofC
                    obtain ⟨hlenA, hallJ⟩ := hofC
                    have hps'Core : ∀ p ∈ ps', isNatCoreRep (repOf P cert feat (fsh.var p)) = true :=
                      hjpsCore (j, ps') (mem_of_lookup_eq_some_fwd hjl)
                    have hrsCore : ∀ r ∈ ps'.map (fun p => repOf P cert feat (fsh.var p)), isNatCoreRep r = true := by
                      intro r hr; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; exact hps'Core p hp
                    have hsafeZip : ∀ p ∈ (ps'.map (fun q => repOf P cert feat (fsh.var q))).zip as,
                        safeArgFor' P cert feat fsh p.2 p.1 = true := by
                      intro p hp
                      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hp
                      have hiP : idx < ps'.length := by simp [List.length_zip, hlenA] at hidx; exact hidx
                      have hiA : idx < as.length := by omega
                      have hpEq : p = (repOf P cert feat (fsh.var ps'[idx]), as[idx]) := by
                        rw [← hget]; simp [List.getElem_zip]
                      rw [hpEq]
                      have hmemZ : (ps'[idx], as[idx]) ∈ ps'.zip as := by
                        have hiz : idx < (ps'.zip as).length := by simp [List.length_zip, hiP, hiA]
                        simpa [List.getElem_zip] using List.getElem_mem hiz
                      exact List.all_eq_true.mp hallJ _ hmemZ
                    have hvsLim : ∀ v ∈ vs, ValWithinLimit v :=
                      evalArgs_valWithinLimit_of_safe hρ (by simp [hlenA]) hrsCore hsafeZip hvs
                    have hEnvOkB : EnvOk cert dummyEnc fsh (Fir.bindAll je.env je.params vs) :=
                      Fir.Proof.Shape.envOk_bindAll _ _ _ je.env hjeEnvOk hjePOk hvsOk
                    have hEnvLimB : EnvWithinLimit (Fir.bindAll je.env je.params vs) :=
                      envWithinLimit_bindAll hjeEnvLim hvsLim
                    have hAfterOk : JEntriesDomOk P cert feat fsh (je.after rest) :=
                      JEntriesDomOk.after hjeEnvOk hjeEnvLim (hjeId.symm ▸ hjePOk) hjePCore hjeBOk
                        hjeNoW hjeNoA hjeInR hjeCoreC hjeNf ⟨jpsB, hjpsBCore, hofB⟩ hrestOk
                    cases hch : je.charged with
                    | true =>
                      simp only [↓reduceIte]
                      cases k with
                      | zero => exact ⟨trivial, fun _ hv => by simp [Sem.later] at hv⟩
                      | succ kPred =>
                        simp only [Sem.later]
                        exact ihK kPred (Nat.lt_succ_self kPred) je.body (je.after rest) fsh jpsB
                          (Fir.bindAll je.env je.params vs) hretCore hjeBOk hjeNoW hjeNoA hjeInR hjeCoreC hjeNf
                          hjpsBCore hofB hEnvOkB hEnvLimB hAfterOk
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hwt := Fir.lookupJ_weight j hlook
                      have hjeMeas : je.body.size + Fir.jweight (je.after rest) < m := by
                        rw [Fir.JEntry.jweight_after, ← hmeas]
                        simp only [Code.size, Fir.JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hwt ⊢
                        omega
                      exact ihM (je.body.size + Fir.jweight (je.after rest)) hjeMeas je.body (je.after rest) rfl
                        fsh jpsB (Fir.bindAll je.env je.params vs) hretCore hjeBOk hjeNoW hjeNoA hjeInR hjeCoreC hjeNf
                        hjpsBCore hofB hEnvOkB hEnvLimB hAfterOk
                · simp only [hlen, ↓reduceIte]
                  exact ⟨trivial, fun _ hv => by cases hv⟩
        | case x alts dOpt =>
          cases hCodeOk with
          | case hAltsOk hOptOk =>
            simp only [codeNoWordPrims, codeNoArrPrims, codeCallsInRange, codeNatCoreReps,
              codeOverflowFree', Bool.and_eq_true] at hnoW hnoA hinR hcoreC hofC
            rw [FirEvalWithinLimit_case, Fir.eval_case]
            cases hρx : ρ.get? x with
            | none => exact ⟨trivial, fun _ hv => by simp [Sem.Result.ofOption, Sem.Result.bind] at hv⟩
            | some vx =>
              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
              cases has : vx.asCtor P.known with
              | none => exact ⟨trivial, fun _ hv => by cases hv⟩
              | some ckfs =>
                rcases ckfs with ⟨ck, fs⟩
                exact alts_dom_step_fwd hAltsOk hOptOk hnoW.1 hnoW.2 hnoA.1 hnoA.2 hinR.1 hinR.2
                  hcoreC.1 hcoreC.2 (codeNarrowFree_case hnf).1 (codeNarrowFree_case hnf).2 hofC.1 hofC.2
                  (fun b hbSz hbOk hbNoW hbNoA hbInR hbCore hbNf hbOf =>
                    ihM (b.size + Fir.jweight J) (by rw [← hmeas]; simp only [Code.size]; omega)
                      b J rfl fsh jps ρ hretCore hbOk hbNoW hbNoA hbInR hbCore hbNf hjpsCore hbOf hEnvOk hρ hJOk)
        | tcall g as =>
          cases hCodeOk with
          | tcall hArgsOk _ =>
            simp only [codeCallsInRange, decide_eq_true_eq] at hinR
            rw [FirEvalWithinLimit_tcall, Fir.eval_tcall]
            cases hvs : evalArgs ρ as with
            | none => exact ⟨trivial, fun _ hv => by simp [Sem.Result.ofOption, Sem.Result.bind] at hv⟩
            | some vs =>
              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
              simp only [codeOverflowFree'] at hofC
              cases hfun : P.fun? g with
              | none => simp [hfun] at hofC
              | some gd =>
                simp only [hfun, Bool.and_eq_true, beq_iff_eq] at hofC
                obtain ⟨⟨hlenA, hallArgs⟩, _⟩ := hofC
                obtain ⟨_, _, _, _, hgParamCore, _⟩ := coreProgram_funInfo hcore hfun hinR
                have hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs :=
                  Fir.Proof.Shape.argsSound hEnvOk as (cert.fn g).params vs hArgsOk hvs
                have hrsCore : ∀ r ∈ ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p)),
                    isNatCoreRep r = true := by
                  intro r hr; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; exact hgParamCore p hp
                have hsafeZip : ∀ p ∈ (((gd.params.map Prod.fst).map fun gp => repOf P cert feat ((cert.fn g).var gp)).zip as),
                    safeArgFor' P cert feat fsh p.2 p.1 = true := by
                  intro p hp
                  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hp
                  have hiG : idx < gd.params.length := by simp [List.length_zip, hlenA] at hidx; exact hidx
                  have hiGM : idx < (gd.params.map Prod.fst).length := by simp [hiG]
                  have hiA : idx < as.length := by omega
                  have hpEq : p = (repOf P cert feat ((cert.fn g).var (gd.params.map Prod.fst)[idx]), as[idx]) := by
                    rw [← hget]; simp [List.getElem_zip]
                  rw [hpEq]
                  have hmemZ : ((gd.params.map Prod.fst)[idx], as[idx]) ∈ (gd.params.map Prod.fst).zip as := by
                    have hiz : idx < ((gd.params.map Prod.fst).zip as).length := by simp [List.length_zip, hiG, hiA]
                    simpa [List.getElem_zip] using List.getElem_mem hiz
                  exact List.all_eq_true.mp hallArgs _ hmemZ
                have hvsLim : ∀ v ∈ vs, ValWithinLimit v :=
                  evalArgs_valWithinLimit_of_safe hρ (by simp [hlenA]) hrsCore hsafeZip hvs
                exact hCallK g gd vs hfun hinR hvsOk hvsLim
    intro c J fsh jps ρ hretCore hCodeOk hnoW hnoA hinR hcoreC hnf hjpsCore hofC hEnvOk hρ hJOk
    exact byMeas (c.size + Fir.jweight J) c J rfl fsh jps ρ hretCore hCodeOk hnoW hnoA hinR hcoreC hnf
      hjpsCore hofC hEnvOk hρ hJOk

/-- **Static Overflow-Free Discharge Theorem**: under `TypedForwardDom P cert` and successful
`TypedLower.lowerProgram P cert sched = .ok lp`, every call to any function `f` on well-typed
`ValWithinLimit` arguments satisfies `FirEvalCallWithinLimit P k f vs` for all clocks `k`
(and produces a `ValWithinLimit` return value whenever it terminates). -/
theorem firEvalCallWithinLimit_of_dom {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram}
    (hdom : TypedForwardDom P cert)
    (hlowered : TypedLower.lowerProgram P cert sched = .ok lp) :
    ∀ (k : Nat) (f : FunId) (fd : Fun) (vs : List Fir.Val),
      P.fun? f = some fd → f < P.size →
      ValsOk cert dummyEnc (cert.fn f).params vs →
      (∀ v ∈ vs, ValWithinLimit v) →
      FirEvalCallWithinLimit P k f vs ∧
      (∀ v, Fir.evalCall P k f vs = .ok v → ValWithinLimit v) :=
  fun _ => callDom_of_codeDom hdom (callsInRange_of_lowerProgram hlowered)
    (fun k' _ => codeDomAt_of_dom hdom (callsInRange_of_lowerProgram hlowered) k')

/-- **Whole-Program Forward Simulation over `TypedForwardDom`** (zero dynamic overflow hypotheses!):
under the static decidable domain `TypedForwardDom P cert`, any terminating `Fir.evalCall` on
`TVRs`-related inputs simulates directly in `world` with no manual `FirEvalCallWithinLimit` proof. -/
theorem typed_forward_sound_of_dom {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F) (fw : TypedForwardWorld P cert sched lp enums world)
    (hdom : TypedForwardDom P cert)
    {k : Nat} {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h : Heap F} {v : Fir.Val}
    (htvrs : TVRs P cert (scanFeatures P) h
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (hcall : Fir.evalCall P k f vs = .ok v) :
    ∃ d w h',
      Heap.Extends h h' ∧
      EvalFnN world d (qualified (funName f)) ws h w h' ∧
      EvalFn world (qualified (funName f)) ws h w h' ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v w := by
  have hcore := natCoreProgram_coreProgram hdom.1
  have hdatas := coreProgram_datasNatCoreReps hcore
  obtain ⟨_, _, _, _, hparamCore, _⟩ := coreProgram_funInfo hcore hfun hsz
  have hvsLim : ∀ u ∈ vs, ValWithinLimit u :=
    valWithinLimit_of_tvrs hdatas
      (fun r hr => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; exact hparamCore p hp) htvrs
  have hlim : FirEvalCallWithinLimit P k f vs :=
    (firEvalCallWithinLimit_of_dom hdom fw.lowered k f fd vs hfun hsz hvsOk hvsLim).1
  obtain ⟨d, w, h', ext', evN, htvr⟩ :=
    typed_forward_sound_N fc fw hcore hfun hsz htvrs hvsOk hcall hlim
  exact ⟨d, w, h', ext', evN, evN.toEvalFn, htvr⟩

/-- **Entry-Point Forward Simulation over `TypedForwardDom`** (zero dynamic overflow hypotheses!):
under the static decidable domain `TypedForwardDom P cert`, any terminating `Fir.run` on `< 2^56`
`Nat` arguments `ns` simulates directly through `Prog::main<i>` with no manual
`FirEvalCallWithinLimit` proof. -/
theorem typed_entry_forward_sound_of_dom {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F) (fw : TypedForwardWorld P cert sched lp enums world)
    (hdom : TypedForwardDom P cert)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {ns : List Nat} {k : Nat} {v : Fir.Val}
    (hns : ∀ n ∈ ns, n < natLimit)
    (hrun : Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v) :
    ∃ d w h',
      lp.exportReps[i]? = some (repOf P cert (scanFeatures P) (cert.fn f).ret) ∧
      EvalFnN world d (qualified (entryName i)) (ns.map fun (n : Nat) => .field (n : F)) [] w h' ∧
      EvalFn world (qualified (entryName i)) (ns.map fun (n : Nat) => .field (n : F)) [] w h' ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v w := by
  obtain ⟨fd, _, _, _, hfun, hsz, _, _, _, _, _⟩ := fw.hasEntry_fwd hexp
  have hchk := natCoreProgram_checked hdom.1
  obtain ⟨hpsOk, _⟩ := hchk.funs f fd hfun
  have hparamsEq : (cert.fn f).params = (fd.params.map Prod.fst).map (cert.fn f).var :=
    paramsOk_eq_map_fwd hpsOk
  have hcall : Fir.evalCall P k f (ns.map fun n => .lit (.nat n)) = .ok v := by
    simpa [Fir.run_eq] using hrun
  have hnsLen : ns.length = fd.params.length := by
    cases k with
    | zero =>
      rw [Fir.evalCall_of P 0 hfun] at hcall
      simp [Fir.callFun] at hcall; split at hcall <;> simp at hcall
    | succ k' =>
      rw [Fir.evalCall_of P (k' + 1) hfun] at hcall
      simp only [Fir.callFun, List.length_map] at hcall
      split at hcall
      · exact ‹ns.length = fd.params.length›
      · cases hcall
  have hvsOk : ValsOk cert dummyEnc (cert.fn f).params (ns.map fun n => .lit (.nat n)) := by
    rw [hparamsEq]
    have hgo : ∀ (ps : List Var) (ms : List Nat),
        ps.length = ms.length →
        (∀ p ∈ ps, (Shape.natLt natLimit).le ((cert.fn f).var p) = true) →
        (∀ m ∈ ms, m < natLimit) →
        ValsOk cert dummyEnc (ps.map (cert.fn f).var) (ms.map fun n => .lit (.nat n)) := by
      intro ps; induction ps with
      | nil => intro ms hl _ _; cases ms with | nil => exact .nil | cons _ _ => cases hl
      | cons p pt ih =>
        intro ms hl hle hm
        cases ms with
        | nil => cases hl
        | cons m mt =>
          exact .cons
            (Fir.Proof.Shape.leSound dummyEnc cert _ _ _ (hle p List.mem_cons_self) (.natLt (hm m List.mem_cons_self)))
            (ih mt (Nat.succ.inj hl) (fun q hq => hle q (List.mem_cons_of_mem _ hq))
              (fun k hk => hm k (List.mem_cons_of_mem _ hk)))
    exact hgo (fd.params.map Prod.fst) ns (by simp [hnsLen])
      (natCoreProgram_exportParam_le hdom.1 hexp hfun) hns
  have hvsLim : ∀ u ∈ (ns.map fun n => Fir.Val.lit (.nat n)), ValWithinLimit u := by
    intro u hu; obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hu; exact .nat (hns n hn)
  have hlim : FirEvalCallWithinLimit P k f (ns.map fun n => .lit (.nat n)) :=
    (firEvalCallWithinLimit_of_dom hdom fw.lowered k f fd _ hfun hsz hvsOk hvsLim).1
  exact typed_entry_forward_sound fc fw hdom.1 hexp hns hrun hlim

end StaticOverflowFreeDischarge

end ForwardWholeProgram

/-! ## Section 4 — Concrete Closed Goldilocks Non-Vacuity Witnesses & Axiom Fences -/

section GoldilocksWitness

private def tblByteInputs (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "U8Byte::byte_inputs"
    rowType := .tuple [.field]
    rows := (List.range 256).map fun (x : Nat) => .tuple [.field (x : F)] }

private def tblByteUnits (F : Type) : Aiur.Table F :=
  { name := "U8Byte::byte_units"
    rowType := .tuple []
    rows := (List.range 256).map fun (_ : Nat) => .tuple [] }

private def u8ByteWitnessTables (F : Type) [Field F] [DecidableEq F] : Aiur.Program F :=
  { functions := []
    enums := []
    tables := [tblByteInputs F, tblByteUnits F]
    maps :=
      [ { name := "U8Byte::check"
          params := [("x", .field)]
          result := .tuple []
          input := "U8Byte::byte_inputs"
          output := "U8Byte::byte_units" } ] }

private theorem witness_fst_mem_of_mem_zipIdx {α : Type} :
    ∀ {xs : List α} {k : Nat} {e : α × Nat}, e ∈ xs.zipIdx k → e.1 ∈ xs
  | [], _, _, h => by simp [List.zipIdx] at h
  | _ :: _, _, _, h => by
    simp only [List.zipIdx, List.mem_cons] at h
    rcases h with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (witness_fst_mem_of_mem_zipIdx htl)

private theorem witness_forIn_list_ok {α ε : Type} (xs : List α) (f : α → Except ε Unit)
    (hall : ∀ x ∈ xs, f x = Except.ok ()) :
    forIn xs PUnit.unit (fun x _ => do f x; pure (ForInStep.yield PUnit.unit)) =
      Except.ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.forIn_cons, hall hd List.mem_cons_self]
    simp only [bind, Except.bind, pure, Except.pure]
    exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem witness_byteInputs_nodup {F : Type} [Field F] (fc : FieldCompatible64 F) :
    (tblByteInputs F).rows.Nodup := by
  simp only [tblByteInputs]
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb hEq
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at hEq
  exact fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hEq

private theorem witness_list_find?_cons_true {α : Type} {p : α → Bool} {a : α} {xs : List α}
    (h : p a = true) : (a :: xs).find? p = some a := by
  simp [List.find?, h]

private theorem witness_list_find?_cons_false {α : Type} {p : α → Bool} {a : α} {xs : List α}
    (h : p a = false) : (a :: xs).find? p = xs.find? p := by
  simp [List.find?, h]

private theorem witness_u8ByteTables_typecheck {F : Type} [Field F] [DecidableEq F]
    (fc : FieldCompatible64 F) :
    Aiur.typecheck (u8ByteWitnessTables F) = .ok () := by
  let P := u8ByteWitnessTables F
  have hcnF : Aiur.Ty.checkNames [] .field = .ok () := by simp [Aiur.Ty.checkNames]
  have hcnT0 : Aiur.Ty.checkNames [] (.tuple []) = .ok () := by
    simp [Aiur.Ty.checkNames, forIn, bind, Except.bind, pure, Except.pure]
  have hcnT1 : Aiur.Ty.checkNames [] (.tuple [.field]) = .ok () := by
    simp [Aiur.Ty.checkNames, forIn, bind, Except.bind, pure, Except.pure]
  have hpfT0 : Aiur.Ty.pointerFree [] (.tuple []) = true := by
    simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
      Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, hcnT0,
      List.mapM, List.mapM.loop, bind, Except.bind, pure, Except.pure]
  have hpfT1 : Aiur.Ty.pointerFree [] (.tuple [.field]) = true := by
    simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
      Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, hcnT1,
      List.mapM, List.mapM.loop, bind, Except.bind, pure, Except.pure]
  have hTnames : P.tables.map (·.name) = ["U8Byte::byte_inputs", "U8Byte::byte_units"] := by
    simp only [P, u8ByteWitnessTables, List.map, tblByteInputs, tblByteUnits]
  have hndT : Aiur.findDuplicate (P.tables.map (·.name)) [] = none := by rw [hTnames]; decide
  have hMnames : P.functions.map (·.name) ++ P.maps.map (·.name) = ["U8Byte::check"] := rfl
  have hndF : Aiur.findDuplicate (P.functions.map (·.name) ++ P.maps.map (·.name)) [] = none := by
    rw [hMnames]; decide
  have hforT : forIn P.tables PUnit.unit
      (fun t _ => do Aiur.checkTable P t; pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
    refine witness_forIn_list_ok P.tables (Aiur.checkTable P) fun t ht => ?_
    have hPE : P.enums = [] := rfl
    simp only [P, u8ByteWitnessTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Aiur.checkTable
      have hrows := witness_forIn_list_ok ((tblByteInputs F).rows.zipIdx)
        (Aiur.checkTableRow P (tblByteInputs F)) fun e he => by
          have hm := witness_fst_mem_of_mem_zipIdx he
          simp only [tblByteInputs, List.mem_map] at hm
          obtain ⟨_, _, he1⟩ := hm
          have hty : e.1.type = .tuple [.field] := by rw [← he1]; simp [Value.type]
          have hwf : e.1.wellFormed [] = true := by rw [← he1]; simp [Value.wellFormed]
          simp [Aiur.checkTableRow, hPE, show (tblByteInputs F).rowType = .tuple [.field] from rfl, hty, hwf]
      have h1 : ((tblByteInputs F).rowType.checkNames P.enums).mapError Aiur.CheckError.invalidDeclarations = .ok () := by
        rw [hPE, show (tblByteInputs F).rowType = .tuple [.field] from rfl, hcnT1]; rfl
      have h2 : Aiur.requirePointerFree P.enums s!"table '{(tblByteInputs F).name}'" (tblByteInputs F).rowType = .ok () := by
        rw [hPE, show (tblByteInputs F).rowType = .tuple [.field] from rfl]
        simp [Aiur.requirePointerFree, hpfT1]
      rw [h1, h2]
      show (do
        Except.ok ()
        Except.ok ()
        forIn ((tblByteInputs F).rows.zipIdx) PUnit.unit
          (fun e _ => do Aiur.checkTableRow P (tblByteInputs F) e; pure (ForInStep.yield PUnit.unit))
        pure PUnit.unit) = Except.ok ()
      rw [hrows]; rfl
    · unfold Aiur.checkTable
      have hrows := witness_forIn_list_ok ((tblByteUnits F).rows.zipIdx)
        (Aiur.checkTableRow P (tblByteUnits F)) fun e he => by
          have hm := witness_fst_mem_of_mem_zipIdx he
          simp only [tblByteUnits, List.mem_map] at hm
          obtain ⟨_, _, he1⟩ := hm
          have hty : e.1.type = .tuple [] := by rw [← he1]; simp [Value.type]
          have hwf : e.1.wellFormed [] = true := by rw [← he1]; simp [Value.wellFormed]
          simp [Aiur.checkTableRow, hPE, show (tblByteUnits F).rowType = .tuple [] from rfl, hty, hwf]
      have h1 : ((tblByteUnits F).rowType.checkNames P.enums).mapError Aiur.CheckError.invalidDeclarations = .ok () := by
        rw [hPE, show (tblByteUnits F).rowType = .tuple [] from rfl, hcnT0]; rfl
      have h2 : Aiur.requirePointerFree P.enums s!"table '{(tblByteUnits F).name}'" (tblByteUnits F).rowType = .ok () := by
        rw [hPE, show (tblByteUnits F).rowType = .tuple [] from rfl]
        simp [Aiur.requirePointerFree, hpfT0]
      rw [h1, h2]
      show (do
        Except.ok ()
        Except.ok ()
        forIn ((tblByteUnits F).rows.zipIdx) PUnit.unit
          (fun e _ => do Aiur.checkTableRow P (tblByteUnits F) e; pure (ForInStep.yield PUnit.unit))
        pure PUnit.unit) = Except.ok ()
      rw [hrows]; rfl
  have hforM : forIn P.maps PUnit.unit
      (fun m _ => do Aiur.checkMap P m; pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
    refine witness_forIn_list_ok P.maps (Aiur.checkMap P) fun m hm => ?_
    simp only [P, u8ByteWitnessTables, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hndRows : Aiur.tableRowsNodup (tblByteInputs F).rows = true := by
      rw [Aiur.tableRowsNodup_eq]; exact decide_eq_true (witness_byteInputs_nodup fc)
    have hfindIn : P.findTable? "U8Byte::byte_inputs" = some (tblByteInputs F) :=
      witness_list_find?_cons_true (by simp only [tblByteInputs]; decide)
    have hfindOut : P.findTable? "U8Byte::byte_units" = some (tblByteUnits F) :=
      (witness_list_find?_cons_false (by simp only [tblByteInputs]; decide)).trans
      (witness_list_find?_cons_true (by simp only [tblByteUnits]; decide))
    have hlen : (tblByteInputs F).rows.length = (tblByteUnits F).rows.length := by
      simp only [tblByteInputs, tblByteUnits, List.length_map]
    have hdup : Aiur.findDuplicate ["x"] [] = none := by decide
    have hPE : P.enums = [] := rfl
    unfold Aiur.checkMap
    rw [hPE]
    have hforP : forIn [("x", Aiur.Ty.field)] PUnit.unit
        (fun (p : String × Aiur.Ty) _ => do (p.2.checkNames []).mapError Aiur.CheckError.invalidDeclarations; pure (ForInStep.yield PUnit.unit)) =
        Except.ok PUnit.unit :=
      witness_forIn_list_ok [("x", Aiur.Ty.field)]
        (fun p => (p.2.checkNames []).mapError Aiur.CheckError.invalidDeclarations)
        (fun p hp => by simp at hp; rcases hp with rfl; simp [hcnF, Except.mapError])
    simp only [List.map, bind, Except.bind, pure, Except.pure] at hforP ⊢
    rw [hforP, hcnT0, hdup, hfindIn, hfindOut]
    dsimp only
    rw [show (tblByteInputs F).rowType = .tuple [.field] from rfl,
        show (tblByteUnits F).rowType = .tuple [] from rfl, hlen, hndRows]
    simp only [Aiur.requireType, Aiur.requirePointerFree, hpfT1, hpfT0,
      Except.mapError, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hchkT : Aiur.checkTables P = .ok () := by
    unfold Aiur.checkTables
    rw [hndT]
    simp only [bind, Except.bind, pure, Except.pure] at hforT hforM ⊢
    rw [hforT, hforM]
  unfold Aiur.typecheck
  have hdecls : (Aiur.checkDeclarations ([] : Aiur.Declarations)).mapError
      Aiur.CheckError.invalidDeclarations = .ok () := by
    simp [Aiur.checkDeclarations, Aiur.duplicateName, Except.mapError, forIn, bind, Except.bind, pure, Except.pure]
  have hPE : P.enums = [] := rfl
  have hPF : P.functions = [] := rfl
  rw [hPE, hdecls, hndF, hchkT, hPF]
  simp [forIn, bind, Except.bind, pure, Except.pure]

private def mkByte256Source {F : Type} [Field F] [DecidableEq F]
    (fc : FieldCompatible64 F) (prog : Aiur.Generic.Program Nat) : Generic.Source F :=
  { program :=
      { functions := prog.functions.map fun f =>
          { name := qualified f.name
            params := f.params
            result := f.result
            body := qualifyExprF F f.body
            isInline := f.isInline } }
    tables := u8ByteWitnessTables F
    tablesChecked := witness_u8ByteTables_typecheck fc }

private theorem checkU8ByteTable_mkByte256Source {F : Type} [Field F] [DecidableEq F]
    (fc : FieldCompatible64 F) (prog : Aiur.Generic.Program Nat) :
    checkU8ByteTable (mkByte256Source fc prog) = true := by
  unfold checkU8ByteTable
  have hfindNone : (mkByte256Source fc prog).program.findFunction? "U8Byte::check" = none := by
    unfold Aiur.Generic.Program.findFunction?
    rw [List.find?_eq_none]
    intro g hg
    simp only [mkByte256Source, List.mem_map] at hg
    obtain ⟨f, _, rfl⟩ := hg
    simp only [qualified, moduleName, beq_iff_eq]
    intro hEq
    have hlist := congrArg String.toList hEq
    simp [String.toList_append] at hlist
  have hnoFn : World.checkNoFunction (mkByte256Source fc prog) "U8Byte::check" = true := by
    unfold World.checkNoFunction Aiur.Generic.Program.sourceFunction?
    have hkey : (Instance.ofSymbol "U8Byte::check").toOption = some ⟨"U8Byte::check", []⟩ := rfl
    simp only [bind, Option.bind, hkey, hfindNone, Option.isNone_none]
  have hmap : World.checkMap (mkByte256Source fc prog) "U8Byte::check"
      "U8Byte::byte_inputs" "U8Byte::byte_units" = true := by
    have hf : (mkByte256Source fc prog).tables.findMap? "U8Byte::check" =
        some { name := "U8Byte::check", params := [("x", .field)], result := .tuple [],
               input := "U8Byte::byte_inputs", output := "U8Byte::byte_units" } :=
      witness_list_find?_cons_true (by decide)
    simp only [World.checkMap, hf, decide_true, Bool.and_self]
  have htblIn : World.checkTable (mkByte256Source fc prog) "U8Byte::byte_inputs"
      ((List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]) = true := by
    have hf : (mkByte256Source fc prog).tables.findTable? "U8Byte::byte_inputs" =
        some (tblByteInputs F) :=
      witness_list_find?_cons_true (by simp only [tblByteInputs]; decide)
    simp only [World.checkTable, hf]
    exact decide_eq_true rfl
  have htblOut : World.checkTable (mkByte256Source fc prog) "U8Byte::byte_units"
      ((List.range 256).map fun (_ : Nat) => .tuple []) = true := by
    have hf : (mkByte256Source fc prog).tables.findTable? "U8Byte::byte_units" =
        some (tblByteUnits F) :=
      (witness_list_find?_cons_false (by simp only [tblByteInputs]; decide)).trans
      (witness_list_find?_cons_true (by simp only [tblByteUnits]; decide))
    simp only [World.checkTable, hf]
    exact decide_eq_true rfl
  simp only [hnoFn, hmap, htblIn, htblOut, Bool.and_self]

private theorem checkFunctionsTyped_mkByte256Source {F : Type} [Field F] [DecidableEq F]
    (fc : FieldCompatible64 F) (prog : Aiur.Generic.Program Nat)
    (hnd : (prog.functions.map (·.name)).Nodup)
    (htys : ∀ g ∈ prog.functions, ∀ p ∈ g.params, p.2.toCore = tyToCore p.2) :
    checkFunctionsTyped (mkByte256Source fc prog) prog = true := by
  unfold checkFunctionsTyped
  rw [List.all_eq_true]
  intro g hg
  unfold checkFnTyped
  let mkFn : Lower.Fn → Aiur.Generic.Function F := fun f =>
    { name := qualified f.name
      params := f.params
      result := f.result
      body := qualifyExprF F f.body
      isInline := f.isInline }
  have hfind : (mkByte256Source fc prog).program.findFunction? (qualified g.name) = some (mkFn g) := by
    unfold Aiur.Generic.Program.findFunction?
    have hgo : ∀ (fs : List Lower.Fn),
        (fs.map (·.name)).Nodup → g ∈ fs →
        (fs.map mkFn).find? (·.name == qualified g.name) = some (mkFn g) := by
      intro fs; induction fs with
      | nil => intro _ hm; cases hm
      | cons hd tl ih =>
        intro hnd' hm
        rw [List.map_cons, List.nodup_cons] at hnd'
        simp only [List.map_cons, List.find?_cons]
        rcases List.mem_cons.mp hm with rfl | htl
        · simp [mkFn]
        · have hne : hd.name ≠ g.name := fun heq => hnd'.1 (heq ▸ List.mem_map.mpr ⟨g, htl, rfl⟩)
          have hqne : qualified hd.name ≠ qualified g.name := by
            intro hq; apply hne
            simp only [qualified, moduleName] at hq
            have h1 := congrArg String.toList hq
            simp only [String.toList_append] at h1
            exact String.ext_iff.mpr (List.append_cancel_left h1)
          simp only [mkFn, beq_false_of_ne hqne]
          exact ih hnd'.2 htl
    exact hgo prog.functions hnd hg
  rw [hfind]
  simp only [mkFn, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, and_true, true_and]
  exact List.map_congr_left fun p hp => by simp [htys g hg p hp]

private theorem natDigits_zero : natDigits 0 = ['0'] := by rw [natDigits]; rfl
private theorem funName_zero : funName 0 = "f0" := by unfold funName; rw [natDigits_zero]
private theorem entryName_zero : entryName 0 = "main0" := by unfold entryName; rw [natDigits_zero]

private def dummyLoweredProgram : LoweredProgram :=
  { program := { functions := [] }, cert := {}, demand := {}, tier := .none, exportReps := [] }

/-- Concrete FIR program `f(x) = x + 1` (single exported function `0`). -/
def constAddProg : Program :=
  { funs := Src.NatMap.leaf.insert 0
      { key := default
        params := [(0, .obj)]
        body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1))
        vars := 2 }
    size := 1
    exports := [0]
    ctors := []
    known := {} }

/-- Concrete shape certificate for `constAddProg`: `f : Nat → Nat`. -/
def constAddCert : ShapeCert :=
  { funs := Src.NatMap.leaf.insert 0
      { params := [.nat]
        ret := .nat
        vars := (Src.NatMap.leaf.insert 0 .nat).insert 1 .nat
        joins := .leaf }
    datas := []
    enums := [] }

/-- Lowered `constAddProg` produced by `TypedLower.lowerProgram`. -/
def constAddLp : LoweredProgram :=
  match TypedLower.lowerProgram constAddProg constAddCert {} with
  | .ok lp => lp
  | .error _ => dummyLoweredProgram

/-- Concrete closed `Generic.Source Aiur.Library.U32.Goldilocks.F` for `constAddProg`
backed by the real 256-row Goldilocks `U8Byte::check` lookup table. -/
def constAddSource : Generic.Source Aiur.Library.U32.Goldilocks.F :=
  mkByte256Source fieldCompatible64_goldilocks constAddLp.program

private theorem constAdd_lowered :
    TypedLower.lowerProgram constAddProg constAddCert {} = .ok constAddLp := by
  unfold constAddLp
  cases h : TypedLower.lowerProgram constAddProg constAddCert {} with
  | ok lp => rfl
  | error _ =>
    exfalso
    have hok : (TypedLower.lowerProgram constAddProg constAddCert {}).isOk = true := by decide
    rw [h] at hok; cases hok

private theorem constAdd_natCore : natCoreProgram constAddProg constAddCert = true := by
  decide

private theorem constAdd_worldCheck :
    checkTypedForwardWorld constAddSource constAddProg constAddCert constAddLp = true := by
  have htier : constAddLp.tier = .byte256 := by decide
  have henums : checkTypedEnums constAddSource constAddProg constAddCert constAddLp = true := by
    have hd : constAddLp.demand.needBytes = false ∧ constAddLp.demand.needObj = false := by decide
    simp [checkTypedEnums, constAddProg, constAddCert, hd.1, hd.2]
  have hnames : constAddLp.program.functions.map (·.name) = ["main0", "f0", "check_u8", "check_u56"] := by
    have hraw : constAddLp.program.functions.map (·.name) = [entryName 0, funName 0, "check_u8", "check_u56"] := rfl
    rw [hraw, entryName_zero, funName_zero]
  have hnd : (constAddLp.program.functions.map (·.name)).Nodup := by rw [hnames]; decide
  have htys : ∀ g ∈ constAddLp.program.functions, ∀ p ∈ g.params, p.2.toCore = tyToCore p.2 := by
    have hptys : constAddLp.program.functions.map (fun g => g.params.map Prod.snd) =
        [[.field], [.field], [.field], [.field]] := rfl
    intro g hg p hp
    have hmemG : g.params.map Prod.snd ∈ [[.field], [.field], [.field], [.field]] :=
      hptys ▸ List.mem_map.mpr ⟨g, hg, rfl⟩
    have hmemP : p.2 ∈ g.params.map Prod.snd := List.mem_map.mpr ⟨p, hp, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemG
    rcases hmemG with h1 | h1 | h1 | h1 <;> rw [h1] at hmemP <;> simp at hmemP <;>
      simp [hmemP, Aiur.Generic.Ty.toCore, tyToCore]
  unfold checkTypedForwardWorld
  rw [htier]
  have hU8 := checkU8ByteTable_mkByte256Source fieldCompatible64_goldilocks constAddLp.program
  have hFns := checkFunctionsTyped_mkByte256Source fieldCompatible64_goldilocks constAddLp.program hnd htys
  change checkU8ByteTable constAddSource = true at hU8
  change checkFunctionsTyped constAddSource constAddLp.program = true at hFns
  simp only [hU8, henums, hFns, Bool.and_self]

/-- **Concrete Closed Goldilocks Non-Vacuity Witness (`f(x) = x + 1` at `x = 41 ↦ 42`)**:
constructively instantiates `TypedForwardWorld` via `typedForwardWorld_of_check` and
`typed_entry_forward_sound` over `Aiur.Library.U32.Goldilocks.F` with ZERO `sorry` and strictly
standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem typed_forward_nonvacuous_const_add :
    Fir.run constAddProg 2 0 [.lit (.nat 41)] = .ok (.lit (.nat 42)) ∧
    ∃ d h',
      EvalFnN constAddSource.world d (qualified (entryName 0))
        [.field (41 : Aiur.Library.U32.Goldilocks.F)] []
        (.field (42 : Aiur.Library.U32.Goldilocks.F)) h' ∧
      EvalFn constAddSource.world (qualified (entryName 0))
        [.field (41 : Aiur.Library.U32.Goldilocks.F)] []
        (.field (42 : Aiur.Library.U32.Goldilocks.F)) h' := by
  have hrun : Fir.run constAddProg 2 0 [.lit (.nat 41)] = .ok (.lit (.nat 42)) := by
    rw [Fir.run_eq, Fir.evalCall_of constAddProg 2 (f := 0) (by rfl)]
    simp only [Fir.callFun, List.length_cons, List.length_nil, ↓reduceIte, Sem.later,
      Fir.bindAll, List.map_cons, List.map_nil]
    rw [Fir.eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
    have hrhs : evalRhs constAddProg (Src.NatMap.leaf.insert 0 (.lit (.nat 41)))
        (.prim .natAdd [.var 0, .lit (.nat 1)]) = .ok (.lit (.nat 42)) := rfl
    rw [hrhs, Sem.Result.bind_ok, Fir.eval_ret]
    rfl
  have hlim : FirEvalCallWithinLimit constAddProg 2 0 [.lit (.nat 41)] := by
    rw [FirEvalCallWithinLimit_of]
    change FirEvalWithinLimit constAddProg 1 (Src.NatMap.leaf.insert 0 (.lit (.nat 41))) []
      (.bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)))
    rw [FirEvalWithinLimit_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
    refine ⟨.nat (by decide), ?_⟩
    rw [FirEvalWithinLimit.eq_def]; trivial
  have fw := typedForwardWorld_of_check fieldCompatible64_goldilocks constAdd_lowered
    constAddSource constAdd_worldCheck
  obtain ⟨d, w, h', _, evN, evFn, htvr⟩ :=
    typed_entry_forward_sound fieldCompatible64_goldilocks fw constAdd_natCore
      (i := 0) (f := 0) rfl (ns := [41])
      (fun n hn => by simp only [List.mem_singleton] at hn; subst hn; decide) hrun hlim
  have hrep : repOf constAddProg constAddCert (scanFeatures constAddProg) (constAddCert.fn 0).ret =
      .nat natLimit := rfl
  rw [hrep] at htvr
  cases htvr with
  | nat _ => exact ⟨hrun, d, h', evN, evFn⟩

/-- Concrete FIR program `g(x) = x - 1` (`natPred`, satisfying the full static `TypedForwardDom`). -/
def predProg : Program :=
  { funs := Src.NatMap.leaf.insert 0
      { key := default
        params := [(0, .obj)]
        body := .bind 1 (.prim .natPred [.var 0]) (.ret (.var 1))
        vars := 2 }
    size := 1
    exports := [0]
    ctors := []
    known := {} }

/-- Lowered `predProg` produced by `TypedLower.lowerProgram`. -/
def predLp : LoweredProgram :=
  match TypedLower.lowerProgram predProg constAddCert {} with
  | .ok lp => lp
  | .error _ => dummyLoweredProgram

/-- Concrete closed `Generic.Source Aiur.Library.U32.Goldilocks.F` for `predProg`. -/
def predSource : Generic.Source Aiur.Library.U32.Goldilocks.F :=
  mkByte256Source fieldCompatible64_goldilocks predLp.program

private theorem pred_lowered :
    TypedLower.lowerProgram predProg constAddCert {} = .ok predLp := by
  unfold predLp
  cases h : TypedLower.lowerProgram predProg constAddCert {} with
  | ok lp => rfl
  | error _ =>
    exfalso
    have hok : (TypedLower.lowerProgram predProg constAddCert {}).isOk = true := by decide
    rw [h] at hok; cases hok

private theorem pred_dom : TypedForwardDom predProg constAddCert :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem pred_worldCheck :
    checkTypedForwardWorld predSource predProg constAddCert predLp = true := by
  have htier : predLp.tier = .byte256 := by decide
  have henums : checkTypedEnums predSource predProg constAddCert predLp = true := by
    have hd : predLp.demand.needBytes = false ∧ predLp.demand.needObj = false := by decide
    simp [checkTypedEnums, predProg, constAddCert, hd.1, hd.2]
  have hnames : predLp.program.functions.map (·.name) = ["main0", "f0", "check_u8", "check_u56"] := by
    have hraw : predLp.program.functions.map (·.name) = [entryName 0, funName 0, "check_u8", "check_u56"] := rfl
    rw [hraw, entryName_zero, funName_zero]
  have hnd : (predLp.program.functions.map (·.name)).Nodup := by rw [hnames]; decide
  have htys : ∀ g ∈ predLp.program.functions, ∀ p ∈ g.params, p.2.toCore = tyToCore p.2 := by
    have hptys : predLp.program.functions.map (fun g => g.params.map Prod.snd) =
        [[.field], [.field], [.field], [.field]] := rfl
    intro g hg p hp
    have hmemG : g.params.map Prod.snd ∈ [[.field], [.field], [.field], [.field]] :=
      hptys ▸ List.mem_map.mpr ⟨g, hg, rfl⟩
    have hmemP : p.2 ∈ g.params.map Prod.snd := List.mem_map.mpr ⟨p, hp, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemG
    rcases hmemG with h1 | h1 | h1 | h1 <;> rw [h1] at hmemP <;> simp at hmemP <;>
      simp [hmemP, Aiur.Generic.Ty.toCore, tyToCore]
  unfold checkTypedForwardWorld
  rw [htier]
  have hU8 := checkU8ByteTable_mkByte256Source fieldCompatible64_goldilocks predLp.program
  have hFns := checkFunctionsTyped_mkByte256Source fieldCompatible64_goldilocks predLp.program hnd htys
  change checkU8ByteTable predSource = true at hU8
  change checkFunctionsTyped predSource predLp.program = true at hFns
  simp only [hU8, henums, hFns, Bool.and_self]

/-- **Concrete Closed Goldilocks Non-Vacuity Witness over `TypedForwardDom` (`g(x) = x - 1` at `x = 43 ↦ 42`)**:
constructively instantiates `TypedForwardDom` + `typed_entry_forward_sound_of_dom` with ZERO
dynamic overflow hypotheses and strictly standard axioms! -/
theorem typed_forward_nonvacuous_pred_dom :
    Fir.run predProg 2 0 [.lit (.nat 43)] = .ok (.lit (.nat 42)) ∧
    ∃ d h',
      EvalFnN predSource.world d (qualified (entryName 0))
        [.field (43 : Aiur.Library.U32.Goldilocks.F)] []
        (.field (42 : Aiur.Library.U32.Goldilocks.F)) h' ∧
      EvalFn predSource.world (qualified (entryName 0))
        [.field (43 : Aiur.Library.U32.Goldilocks.F)] []
        (.field (42 : Aiur.Library.U32.Goldilocks.F)) h' := by
  have hrun : Fir.run predProg 2 0 [.lit (.nat 43)] = .ok (.lit (.nat 42)) := by
    rw [Fir.run_eq, Fir.evalCall_of predProg 2 (f := 0) (by rfl)]
    simp only [Fir.callFun, List.length_cons, List.length_nil, ↓reduceIte, Sem.later,
      Fir.bindAll, List.map_cons, List.map_nil]
    rw [Fir.eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
    have hrhs : evalRhs predProg (Src.NatMap.leaf.insert 0 (.lit (.nat 43)))
        (.prim .natPred [.var 0]) = .ok (.lit (.nat 42)) := rfl
    rw [hrhs, Sem.Result.bind_ok, Fir.eval_ret]
    rfl
  have fw := typedForwardWorld_of_check fieldCompatible64_goldilocks pred_lowered
    predSource pred_worldCheck
  obtain ⟨d, w, h', _, evN, evFn, htvr⟩ :=
    typed_entry_forward_sound_of_dom fieldCompatible64_goldilocks fw pred_dom
      (i := 0) (f := 0) rfl (ns := [43])
      (fun n hn => by simp only [List.mem_singleton] at hn; subst hn; decide) hrun
  have hrep : repOf predProg constAddCert (scanFeatures predProg) (constAddCert.fn 0).ret =
      .nat natLimit := rfl
  rw [hrep] at htvr
  cases htvr with
  | nat _ => exact ⟨hrun, d, h', evN, evFn⟩

end GoldilocksWitness

/-! ### Axiom Hygiene Fences (`S4-01`) -/

/-- info: 'IxCC.AiurBackend.TypedForward.typed_forward_sound_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_forward_sound_N

/-- info: 'IxCC.AiurBackend.TypedForward.typed_forward_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_forward_sound

/-- info: 'IxCC.AiurBackend.TypedForward.typed_entry_forward_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_forward_sound

/-- info: 'IxCC.AiurBackend.TypedForward.typed_forward_sound_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_forward_sound_of_dom

/-- info: 'IxCC.AiurBackend.TypedForward.typed_entry_forward_sound_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_forward_sound_of_dom

/-- info: 'IxCC.AiurBackend.TypedForward.typed_forward_nonvacuous_const_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_forward_nonvacuous_const_add

/-- info: 'IxCC.AiurBackend.TypedForward.typed_forward_nonvacuous_pred_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_forward_nonvacuous_pred_dom

end IxCC.AiurBackend.TypedForward
