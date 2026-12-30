import IxCCAiur.InlineFuseDynamic
import IxCCAiur.ParamsEntrySound

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.InlineFuseNonVac

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower (Expr Pat Fn qualified qualifyName qualifyPat qualifyPatF qualifyExpr qualifyExprF isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (no_evalExit_of_plain)
open IxCC.AiurBackend.TypedRep (u8Ty u32Ty u64Ty)
open IxCC.AiurBackend.TypedLower
  (LoweredProgram checkU24Fn checkU56Fn split32_24Fn subBorrow56Fn mul56Fn divmod56Fn
   pow56LoopFn pow56Fn u32MulFn u32OfFieldFn u32ShrFn u32ShlFn u64ShrFn u64ShlFn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN)
open IxCC.AiurBackend.InlineFuse
open IxCC.AiurBackend.InlineFuseProof
open IxCC.AiurBackend.InlineFuseDriverBridge

/-! ## Section 4: Concrete Goldilocks Non-Vacuity Witness (`S5-04`) -/

section NonVacuityWitness

/-- Concrete `IxVMIO::read_tag(channel: Field, key: [Field; 32]) -> Field` reader using
`"ixvm.io.tag"`, `"bytes_le"`, and `UInt8::from_fields` (reusing `u32SpecWitnessTables`'s
`UInt8::range_pair` map). -/
def witnessIxVMReadTagFn (F : Type) [Field F] : Aiur.Generic.Function F :=
  { name := "IxVMIO::read_tag"
    params := [("channel", .field), ("key", .array .field 32)]
    result := .field
    isInline := false
    body :=
      .letValue (.bind "tag")
        (.hint .field (.tuple [.var "channel", .var "key"]) "ixvm.io.tag") <|
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "tag") "bytes_le") <|
      .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"]) <|
      .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"]) <|
      .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"]) <|
      .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .var "b7"]) <|
      .letValue .wildcard
        (.builtin (.assertEq (Lower.assertion "ixvm.io.tag top byte")) [.var "b7", .literal 0]) <|
      .var "tag" }

/-- Concrete outer wrapper `"IxVM::verify_claim"` exempted by `skip := ["IxVM::verify_claim"]`. -/
def witnessVerifyClaimFn (F : Type) [NatCast F] : Aiur.Generic.Function F :=
  { name := "IxVM::verify_claim"
    params := [("ch", .field), ("key", .array .field 32), ("a", .field), ("b", .field)]
    result := .field
    isInline := false
    body := .call "Prog::params_entry" (some []) [.var "ch", .var "key", .var "a", .var "b"] }

/-- `ParamsEntry`-style lowered function calling BOTH `IxVMIO::read_tag` and fused `f0`. -/
def witnessParamsEntryFn : Fn :=
  { name := "params_entry"
    params := [("ch", .field), ("key", .array .field 32), ("a", .field), ("b", .field)]
    result := .field
    isInline := false
    body :=
      Lower.letE "t" (Lower.callE "IxVMIO::read_tag" [Lower.vE "ch", Lower.vE "key"]) <|
      Lower.callE "f0" [Lower.vE "t", Lower.vE "a", Lower.vE "b"] }

/-- Inlinable `UInt32` helper `f1(a, b, c) = UInt32::add(UInt32::add(a, b), c)` that
`InlineFuse` inlines into `f0`, peephole-fuses into `UInt32::add3`, and prunes. -/
def witnessInlineAddFn : Fn :=
  { name := "f1"
    params := [("a", u32Ty), ("b", u32Ty), ("c", u32Ty)]
    result := u32Ty
    isInline := true
    body := Lower.callE "UInt32::add"
      [Lower.callE "UInt32::add" [Lower.vE "a", Lower.vE "b"], Lower.vE "c"] }

/-- Lowered `f0(x, y, z)` converting fields via `u32_of_field`, invoking `f1`, and returning
the compacted word. -/
def witnessFusedRootFn : Fn :=
  { name := "f0"
    params := [("x", .field), ("y", .field), ("z", .field)]
    result := .field
    isInline := false
    body :=
      Lower.letE "ux" (Lower.callE "u32_of_field" [Lower.vE "x"]) <|
      Lower.letE "uy" (Lower.callE "u32_of_field" [Lower.vE "y"]) <|
      Lower.letE "uz" (Lower.callE "u32_of_field" [Lower.vE "z"]) <|
      Lower.letE "s" (Lower.callE "f1" [Lower.vE "ux", Lower.vE "uy", Lower.vE "uz"]) <|
      Lower.callE "UInt32::compact_field" [Lower.callE "UInt32::compact" [Lower.vE "s"]] }

/-- Exact `InlineFuse` + `Peephole` result for `witnessFusedRootFn` (`f1` inlined and
fused into `UInt32::add3`). -/
def witnessOptF0 : Fn :=
  { witnessFusedRootFn with
    body :=
      Lower.letE "ux" (Lower.callE "u32_of_field" [Lower.vE "x"]) <|
      Lower.letE "uy" (Lower.callE "u32_of_field" [Lower.vE "y"]) <|
      Lower.letE "uz" (Lower.callE "u32_of_field" [Lower.vE "z"]) <|
      Lower.letE "s" (Lower.callE "UInt32::add3" [Lower.vE "ux", Lower.vE "uy", Lower.vE "uz"]) <|
      Lower.callE "UInt32::compact_field" [Lower.callE "UInt32::compact" [Lower.vE "s"]] }

/-- Exact `InlineFuse` + `Peephole` result for `witnessInlineAddFn` (fused into `UInt32::add3`,
then pruned as unreachable from `["params_entry"]`). -/
def witnessOptF1 : Fn :=
  { witnessInlineAddFn with
    body := Lower.callE "UInt32::add3" [Lower.vE "a", Lower.vE "b", Lower.vE "c"] }

/-- Unfused witness function list: `params_entry` (calling `IxVMIO::read_tag`), `f0`, `f1`,
and ONLY `u32_of_field` (omitting unused `u32_shr`, `u32_shl`, `u32_mul`!). -/
def witnessOrigFns : List Fn :=
  [witnessParamsEntryFn, witnessFusedRootFn, witnessInlineAddFn, u32OfFieldFn]

/-- Concrete post-`optimizeFns` function list for `witnessOrigFns`. -/
def witnessOptFns : List Fn :=
  [witnessParamsEntryFn, witnessOptF0, witnessOptF1, u32OfFieldFn]

/-- Concrete post-`pruneUnreachable ["params_entry"]` function list (dropping dead `f1`). -/
def witnessPrunedFns : List Fn :=
  [witnessParamsEntryFn, witnessOptF0, u32OfFieldFn]

/-- Unfused witness `LoweredProgram` at tier `.u32`. -/
def witnessLpOrig : LoweredProgram :=
  { program := { functions := witnessOrigFns }
    tier := .u32
    exportReps := [.nat 56]
    demand := {}
    cert := {} }

def witnessSkip : List String := ["IxVM::verify_claim"]
def witnessRoots : List String := ["params_entry"]

private def witnessU32ArrTy : Aiur.Generic.Ty := .array .field 4

private def mkWitnessProgFn' (F : Type) [NatCast F] (f : Fn) : Aiur.Generic.Function F :=
  { name := qualified f.name
    params := f.params.map fun (n, t) => (n, if t == u32Ty then witnessU32ArrTy else t)
    result := if f.result == u32Ty then witnessU32ArrTy else f.result
    body := qualifyExprF F f.body
    isInline := f.isInline }

/-- Elaborated `Generic.Program F` combining the 32 `UInt8`/`UInt32` library functions,
`IxVMIO::read_tag`, outer wrapper `IxVM::verify_claim`, and the fused & pruned `Prog::`
functions `witnessPrunedFns` (proved below to equal `pruneUnreachable witnessRoots (optimizeFns witnessOrigFns)`). -/
def witnessPrunedProgram (F : Type) [Field F] : Aiur.Generic.Program F :=
  let u32Libs := (u32SpecWitnessProgram F).functions.take 32
  let progFns := witnessPrunedFns.map (mkWitnessProgFn' F)
  { functions := u32Libs ++ [witnessIxVMReadTagFn F, witnessVerifyClaimFn F] ++ progFns }

/-- Real concrete `Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F` witnessing
`checkInlineFuseDriverExceptDynamic` + `U32WorldSpecBounded` with `IxVMIO::read_tag`,
outer wrapper `IxVM::verify_claim`, `InlineFuse` + `Peephole` `UInt32::add3` fusion,
and partial `UInt32` helpers (`u32_of_field` only). -/
def witnessSourceGoldilocks : Generic.Source U32.Goldilocks.F :=
  ⟨witnessPrunedProgram U32.Goldilocks.F,
   u32SpecWitnessTables U32.Goldilocks.F,
   u32SpecWitnessTables_typecheck fieldCompatible64_goldilocks⟩

-- Confirm `f1` is genuinely inlined, `UInt32::add3` is fused in `f0`, and `f1` is pruned:
#guard (pruneUnreachable witnessRoots (optimizeFns witnessOrigFns)).map (·.name) ==
  ["params_entry", "f0", "u32_of_field"]
#guard (coreFns witnessOrigFns).map (·.name) == ["f0", "f1", "u32_of_field"]

-- Confirm `u64ShrFn` and `u64ShlFn` pass `checkInlineFuseSideCondDynamic` and are verbatim
-- fixpoints under `optimizeFns`:
private def u64ShrShlTestFns : List Fn :=
  [ checkU24Fn true, checkU56Fn true, split32_24Fn true, subBorrow56Fn true,
    mul56Fn, divmod56Fn, pow56LoopFn, pow56Fn, u32MulFn, u64ShrFn, u64ShlFn ]

#guard !checkInlineFuseSideCond [] u64ShrShlTestFns
#guard checkInlineFuseSideCondDynamic [] [] u64ShrShlTestFns
#guard isVerbatimUnderOptimize u64ShrShlTestFns u64ShrFn
#guard isVerbatimUnderOptimize u64ShrShlTestFns u64ShlFn

/-! ### Symbolic Kernel Reduction Helpers (Zero `opaque String.hash` / `Acc.rec` Unfolding) -/

/-- HashMap-free mirror of `buildInlineMap` for functions whose inline candidates have `≤ 256` nodes. -/
private def buildInlineMapPure (fns : List Fn) : List (String × Fn) :=
  fns.filterMap fun f =>
    if f.isInline && f.typeParams.isEmpty &&
        (f.name.startsWith "f" || f.name.startsWith "j") &&
        !Lower.hasDoubleColon f.name.toList &&
        Lower.allDistinct (f.params.map Prod.fst) &&
        !callsAny [f.name] f.body then
      some (f.name, f)
    else none

private def inlineAndFoldOncePure (fns : List Fn) (counter : Nat) : List Fn × Nat :=
  let imap := buildInlineMapPure fns
  if imap.isEmpty then
    (fns.map fun f => { f with body := simpExpr 16 [] [] [] f.body }, counter)
  else
    let (fns', counter') := fns.foldl (init := ([], counter)) fun (acc, c) f =>
      let imapHere := imap.filter fun p => p.1 != f.name
      let (inlined, c') := (inlineCallsM imapHere f.body).run c
      let folded := simpExpr 32 [] [] [] inlined
      (acc ++ [{ f with body := folded }], c')
    (fns', counter')

private def optimizeFnsPure (fns : List Fn) : List Fn :=
  let (r1, c1) := inlineAndFoldOncePure fns 0
  let (r2, c2) := inlineAndFoldOncePure r1 c1
  let (r3, _) := inlineAndFoldOncePure r2 c2
  r3.map fun f =>
    let flat := flattenLets 4096 (simpExpr 32 [] [] [] f.body)
    { f with body := foldConstU32OfField (Peephole.rewriteExpr (simpExpr 32 [] [] [] flat)) }

private def smallInlineCandB (fns : List Fn) : Bool :=
  fns.all fun f =>
    (f.isInline || (!f.name.startsWith "j" && (!f.name.startsWith "f" || f.name == "f0"))) &&
    (!(f.isInline && f.typeParams.isEmpty && (f.name.startsWith "f" || f.name.startsWith "j") &&
      !Lower.hasDoubleColon f.name.toList && Lower.allDistinct (f.params.map Prod.fst) &&
      !callsAny [f.name] f.body) || decide (exprNodes f.body ≤ 256))

private def noFJName (fns : List Fn) : Bool :=
  fns.all fun f => !(f.name.startsWith "f" || f.name.startsWith "j")

private theorem decide_le_inlineNodeLimit {n m1 m2 m3 : Nat} {cc : Std.HashMap String Nat}
    {f : Fn} {pr : Std.HashMap String Nat}
    (h : n ≤ m1) : decide (n ≤ inlineNodeLimit m1 m2 m3 cc f pr) = true := by
  unfold inlineNodeLimit
  dsimp only
  split
  · split
    · exact decide_eq_true (Nat.le_trans h (Nat.le_max_left _ _))
    · split
      · exact decide_eq_true (Nat.le_trans h (Nat.le_max_left _ _))
      · exact decide_eq_true h
  · split
    · exact decide_eq_true (Nat.le_trans h (Nat.le_max_left _ _))
    · split
      · exact decide_eq_true (Nat.le_trans h (Nat.le_max_left _ _))
      · exact decide_eq_true h

private theorem buildInlineMap_eq_pure {fns : List Fn} (h : smallInlineCandB fns = true) :
    buildInlineMap fns = buildInlineMapPure fns := by
  unfold buildInlineMap buildInlineMapPure
  have hcongr : ∀ {α β : Type} (l : List α) (f g : α → Option β),
      (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
    intro α β l f g hfg
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filterMap_cons, hfg a List.mem_cons_self,
        ih fun x hx => hfg x (List.mem_cons_of_mem _ hx)]
  apply hcongr
  intro f hf
  have h1 := List.all_eq_true.mp h f hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
  have hjp : ∀ cc mc wm pr sc, (f.isInline || jpFuseEligible cc mc wm f pr sc) = f.isInline := by
    intro cc mc wm pr sc
    rcases h1.1 with hinl | ⟨hnotj, hnotf⟩
    · simp [hinl]
    · unfold jpFuseEligible unmarkedFunCandidateName
      rcases hnotf with hnotf | hf0
      · simp [hnotj, hnotf]
      · simp [bne, hnotj, hf0]
  simp only [hjp]
  rcases h1.2 with h0 | hle
  · simp [h0]
  · rw [decide_le_inlineNodeLimit hle, Bool.and_true]

private theorem inlineAndFoldOnce_eq_pure {fns : List Fn} {c : Nat} (h : smallInlineCandB fns = true) :
    inlineAndFoldOnce fns c = inlineAndFoldOncePure fns c := by
  unfold inlineAndFoldOnce inlineAndFoldOncePure
  dsimp only
  rw [buildInlineMap_eq_pure h]
  rfl

private theorem hoistMatchTailCallsFns_eq_self_of_noInlinableCalls {fns : List Fn}
    (h : fns.all (fun f => noInlinableCalls f.body) = true) (acc : List Fn) (c : Nat) :
    fns.foldl (fun (acc, c) f =>
      let (body', c') := (hoistMatchTailCallM f.body).run c
      (acc ++ [{ f with body := body' }], c')) (acc, c) = (acc ++ fns, c) := by
  induction fns generalizing acc with
  | nil => simp
  | cons f rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons, hoistMatchTailCallM_of_noInlinableCalls c h.1]
    have hfEq : { f with body := f.body } = f := by cases f; rfl
    rw [hfEq, ih h.2 (acc ++ [f]), List.append_assoc, List.singleton_append]

private theorem optimizeFns_eq_pure {fns : List Fn}
    (h0 : hoistMatchTailCallsFns fns 0 = (fns, 0))
    (h1 : smallInlineCandB fns = true)
    (h1h : hoistMatchTailCallsFns (inlineAndFoldOncePure fns 0).1 (inlineAndFoldOncePure fns 0).2 =
      inlineAndFoldOncePure fns 0)
    (h2 : smallInlineCandB (inlineAndFoldOncePure fns 0).1 = true)
    (h2h : hoistMatchTailCallsFns
      (inlineAndFoldOncePure (inlineAndFoldOncePure fns 0).1 (inlineAndFoldOncePure fns 0).2).1
      (inlineAndFoldOncePure (inlineAndFoldOncePure fns 0).1 (inlineAndFoldOncePure fns 0).2).2 =
      inlineAndFoldOncePure (inlineAndFoldOncePure fns 0).1 (inlineAndFoldOncePure fns 0).2)
    (h3 : smallInlineCandB
      (inlineAndFoldOncePure (inlineAndFoldOncePure fns 0).1 (inlineAndFoldOncePure fns 0).2).1 = true) :
    optimizeFns fns = optimizeFnsPure fns := by
  unfold optimizeFns optimizeFnsPure
  rw [h0]
  dsimp only
  rw [inlineAndFoldOnce_eq_pure h1, h1h]
  rw [inlineAndFoldOnce_eq_pure h2, h2h]
  rw [inlineAndFoldOnce_eq_pure h3]

private theorem smallInlineCandB_of_noFJName {ys : List Fn} (h : noFJName ys = true) :
    smallInlineCandB ys = true := by
  rw [smallInlineCandB, List.all_eq_true]
  intro f hf
  have hfj := List.all_eq_true.mp h f hf
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hfj
  simp [hfj.1, hfj.2]

private theorem buildInlineMapPure_eq_nil_of_noFJName {ys : List Fn} (h : noFJName ys = true) :
    buildInlineMapPure ys = [] := by
  induction ys with
  | nil => rfl
  | cons hd tl ih =>
    simp only [noFJName, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [buildInlineMapPure, List.filterMap_cons, h.1, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

private theorem smallInlineCandB_append {xs ys : List Fn}
    (hx : smallInlineCandB xs = true) (hy : smallInlineCandB ys = true) :
    smallInlineCandB (xs ++ ys) = true := by
  simp only [smallInlineCandB, List.all_append, Bool.and_eq_true]
  exact ⟨hx, hy⟩

private theorem foldl_append_shift (step : List Fn × Nat → Fn → List Fn × Nat)
    (hshift : ∀ a1 a2 c f,
      step (a1 ++ a2, c) f = (a1 ++ (step (a2, c) f).1, (step (a2, c) f).2))
    (ys : List Fn) (a1 a2 : List Fn) (c : Nat) :
    ys.foldl step (a1 ++ a2, c) = (a1 ++ (ys.foldl step (a2, c)).1, (ys.foldl step (a2, c)).2) := by
  induction ys generalizing a2 c with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.foldl_cons, hshift]
    exact ih (step (a2, c) f).1 (step (a2, c) f).2

private theorem inlineAndFoldOncePure_append_noFJ {xs ys : List Fn} {c : Nat}
    (hno : noFJName ys = true) (hni : ys.all (fun f => noInlinableCalls f.body) = true) :
    ∃ ys' c', inlineAndFoldOncePure (xs ++ ys) c = ((inlineAndFoldOncePure xs c).1 ++ ys', c') ∧
      ys'.map (·.name) = ys.map (·.name) ∧ noFJName ys' = true ∧
      ys'.all (fun f => noInlinableCalls f.body) = true := by
  unfold inlineAndFoldOncePure
  have hbm : buildInlineMapPure (xs ++ ys) = buildInlineMapPure xs := by
    simp only [buildInlineMapPure, List.filterMap_append]
    rw [show List.filterMap _ ys = [] from buildInlineMapPure_eq_nil_of_noFJName hno, List.append_nil]
  rw [hbm]
  dsimp only
  split
  · refine ⟨ys.map fun f => { f with body := simpExpr 16 [] [] [] f.body }, c, ?_, ?_, ?_, ?_⟩
    · simp [List.map_append]
    · simp [List.map_map]
    · simp only [noFJName, List.all_map]
      exact hno
    · rw [List.all_map, List.all_eq_true]
      intro f hf
      exact noInlinableCalls_simpExpr 16 [] [] [] (List.all_eq_true.mp hni f hf)
  · set imap := buildInlineMapPure xs
    let step : List Fn × Nat → Fn → List Fn × Nat := fun (acc, c) f =>
      let imapHere := imap.filter fun p => p.1 != f.name
      let (inlined, c') := (inlineCallsM imapHere f.body).run c
      let folded := simpExpr 32 [] [] [] inlined
      (acc ++ [{ f with body := folded }], c')
    have hshift : ∀ a1 a2 c0 f,
        step (a1 ++ a2, c0) f = (a1 ++ (step (a2, c0) f).1, (step (a2, c0) f).2) := by
      intro a1 a2 c0 f
      simp only [step]
      cases hrun : (inlineCallsM (imap.filter fun p => p.1 != f.name) f.body).run c0 with
      | mk inlined c' => simp [List.append_assoc]
    have hfold : (xs ++ ys).foldl step ([], c) =
        ((xs.foldl step ([], c)).1 ++ (ys.foldl step ([], (xs.foldl step ([], c)).2)).1,
         (ys.foldl step ([], (xs.foldl step ([], c)).2)).2) := by
      rw [List.foldl_append]
      have hfst : xs.foldl step ([], c) = ((xs.foldl step ([], c)).1 ++ [], (xs.foldl step ([], c)).2) := by
        simp
      conv_lhs => rw [hfst]
      exact foldl_append_shift step hshift ys (xs.foldl step ([], c)).1 [] (xs.foldl step ([], c)).2
    have hnamesY : ∀ (l : List Fn) (acc : List Fn) (c0 : Nat),
        (l.foldl step (acc, c0)).1.map (·.name) = acc.map (·.name) ++ l.map (·.name) := by
      intro l
      induction l with
      | nil => intro acc c0; simp
      | cons f rest ih =>
        intro acc c0
        simp only [List.foldl_cons, ih]
        cases hrun : (inlineCallsM (imap.filter fun p => p.1 != f.name) f.body).run c0 with
        | mk inlined c' =>
          simp only [step, hrun, List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.singleton_append]
    have hnames := hnamesY ys [] (xs.foldl step ([], c)).2
    simp only [List.map_nil, List.nil_append] at hnames
    have hnoEq : noFJName (ys.foldl step ([], (xs.foldl step ([], c)).2)).1 = true := by
      have hmap : ∀ (l : List Fn), noFJName l = (l.map (·.name)).all fun nm => !(nm.startsWith "f" || nm.startsWith "j") := by
        intro l; simp [noFJName, List.all_map]; rfl
      rw [hmap, hnames, ← hmap]; exact hno
    have himapNames : ∀ p ∈ imap, (p.1.startsWith "f" || p.1.startsWith "j") = true := by
      intro p hp
      have hmem : p ∈ buildInlineMapPure xs := hp
      unfold buildInlineMapPure at hmem
      obtain ⟨g, _, hg⟩ := List.mem_filterMap.mp hmem
      split at hg
      · rename_i hcond
        injection hg with hpeq; subst hpeq
        simp only [Bool.and_eq_true] at hcond
        exact hcond.1.1.1.2
      · cases hg
    have hLookupMem : ∀ (l : List (String × Fn)) (nm : String) (v : Fn),
        l.lookup nm = some v → (nm, v) ∈ l := by
      intro l nm v
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.lookup]
        cases hEq : (nm == hd.1)
        · intro h; exact List.mem_cons_of_mem _ (ih h)
        · intro h
          injection h with hv; subst hv
          have hnm : nm = hd.1 := beq_iff_eq.mp hEq
          cases hd; simp_all
    have hniFold : ∀ (l : List Fn) (acc : List Fn) (c0 : Nat),
        acc.all (fun f => noInlinableCalls f.body) = true →
        l.all (fun f => noInlinableCalls f.body) = true →
        (l.foldl step (acc, c0)).1.all (fun f => noInlinableCalls f.body) = true := by
      intro l
      induction l with
      | nil => intro acc c0 hacc _; exact hacc
      | cons f rest ih =>
        intro acc c0 hacc hl
        simp only [List.all_cons, Bool.and_eq_true] at hl
        simp only [List.foldl_cons]
        have himapHere : ∀ nm callee, (imap.filter fun p => p.1 != f.name).lookup nm = some callee →
            (nm.startsWith "f" || nm.startsWith "j") = true :=
          fun nm callee hlu => himapNames (nm, callee) (List.mem_filter.mp (hLookupMem _ nm callee hlu)).1
        have hrun := inlineCallsM_of_noInlinableCalls himapHere c0 hl.1
        have hstep : step (acc, c0) f = (acc ++ [{ f with body := simpExpr 32 [] [] [] f.body }], c0) := by
          simp only [step, hrun]
        rw [hstep]
        apply ih _ _ _ hl.2
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨hacc, noInlinableCalls_simpExpr 32 [] [] [] hl.1⟩
    have hniEq := hniFold ys [] (xs.foldl step ([], c)).2 rfl hni
    exact ⟨(ys.foldl step ([], (xs.foldl step ([], c)).2)).1,
      (ys.foldl step ([], (xs.foldl step ([], c)).2)).2,
      hfold, hnames, hnoEq, hniEq⟩

/-! ### Structural Fixpoint Checkers for `simpExpr` and `flattenLets` -/

mutual

/-- Structurally recursive sufficient condition ensuring `simpExpr fuel [] [] compacts e = e`
for all `fuel` (eliminating `WellFounded.fix` / `Acc.rec` from kernel proofs). -/
private def isSimpFixed (hasCompacts : Bool) : Expr → Bool
  | .var _ | .literal _ | .global _ _ | .control _ _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => isSimpFixedList hasCompacts xs
  | .call nm targs xs =>
    isSimpFixedList hasCompacts xs &&
    !((nm == "u32_of_field" || nm == "UInt32::from_field") && targs == some [] &&
      (hasCompacts || match xs with | [arg] => (matchCompactU32 arg).isSome | _ => false))
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => isSimpFixed hasCompacts x
  | .binary _ x y => isSimpFixed hasCompacts x && isSimpFixed hasCompacts y
  | .letValue p x b =>
    let hc' := hasCompacts ||
      (match p, matchCompactU32 x with | .bind _, some (.var _) => true | _, _ => false)
    isSimpFixed hasCompacts x && isSimpFixed hc' b &&
    match p with
    | .bind v =>
      match x with
      | .var _ => false
      | .construct _ _ _ _ => false
      | _ => match b with
        | .var w => w != v
        | _ => !(isPureCtorOrVar x && !hasFreeVar v b)
    | _ => true
  | .matchValue s arms =>
    isSimpFixed hasCompacts s && isSimpFixedArms hasCompacts arms &&
    match s with | .construct _ (some []) _ _ => false | _ => true

private def isSimpFixedList (hasCompacts : Bool) : List Expr → Bool
  | [] => true
  | x :: xs => isSimpFixed hasCompacts x && isSimpFixedList hasCompacts xs

private def isSimpFixedArms (hasCompacts : Bool) : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => isSimpFixed hasCompacts b && isSimpFixedArms hasCompacts rest

end

mutual

private theorem simpExpr_eq_self_of_isSimpFixed (fuel : Nat) :
    ∀ (e : Expr) (compacts : AliasMap) (hc : Bool),
      (hc = false → compacts = []) →
      isSimpFixed hc e = true →
      simpExpr fuel [] [] compacts e = e
  | .var _, _, _, _, _ => by simp [simpExpr, resolveAlias]
  | .literal _, _, _, _, _ => by simp [simpExpr]
  | .global _ _, _, _, _, _ => by simp [simpExpr]
  | .control _ _, _, _, _, _ => by simp [simpExpr]
  | .tuple xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .array xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .construct _ _ _ xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .constructAs _ _ _ xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .record _ xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .update _ xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .builtin _ xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .repeat x _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .index x _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .slice x _ _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .member x _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .project x _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .store x, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .load x, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .hint _ x _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .neg x, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .binary _ x y, compacts, hc, hhc, h => by
    simp only [isSimpFixed, Bool.and_eq_true] at h
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h.1,
      simpExpr_eq_self_of_isSimpFixed fuel y compacts hc hhc h.2]
  | .call nm targs xs, compacts, hc, hhc, h => by
    simp only [isSimpFixed, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hxs := simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h.1
    rw [simpExpr, hxs]
    by_cases hnm : ((nm == "u32_of_field" || nm == "UInt32::from_field") && targs == some []) = true
    · simp only [hnm, Bool.true_and, Bool.or_eq_false_iff] at h
      obtain ⟨hhcf, hmc⟩ := h.2
      have hcompNil : compacts = [] := hhc hhcf
      subst hcompNil
      simp only [hnm, ↓reduceIte]
      cases xs with
      | nil => simp
      | cons a rest =>
        cases rest with
        | cons _ _ => simp
        | nil =>
          have hnone : matchCompactU32 a = none := by
            cases hm : matchCompactU32 a with
            | none => rfl
            | some _ => simp [hm] at hmc
          cases a with
          | var _ => simp
          | _ => simp [hnone]
    · simp [hnm]
  | .letValue p x b, compacts, hc, hhc, h => by
    simp only [isSimpFixed, Bool.and_eq_true] at h
    obtain ⟨⟨hxF, hbF⟩, hpat⟩ := h
    have hxEq := simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc hxF
    have hsh : shadowMaps (patBoundVars p) [] [] compacts =
        ([], [], compacts.filter fun q => !(patBoundVars p).contains q.1 && !(patBoundVars p).contains q.2) := by
      simp [shadowMaps]
    rw [simpExpr, hxEq]; dsimp only; rw [hsh]
    dsimp only
    let compacts0 : AliasMap := compacts.filter fun q =>
      !(patBoundVars p).contains q.1 && !(patBoundVars p).contains q.2
    have hxb : ∀ (c1 : AliasMap) (hc1 : Bool),
        (hc1 = false → c1 = []) → isSimpFixed hc1 b = true → simpExpr fuel [] [] c1 b = b :=
      fun c1 hc1 h1 h2 => simpExpr_eq_self_of_isSimpFixed fuel b c1 hc1 h1 h2
    have h0 : hc = false → compacts0 = [] := fun hf => by simp [compacts0, hhc hf]
    cases p with
    | bind v =>
      cases x with
      | var _ => simp at hpat
      | construct _ _ _ _ => simp at hpat
      | call nm targs xs =>
        dsimp only
        cases hm : matchCompactU32 (.call nm targs xs) with
        | none =>
          simp only [hm, Bool.or_false] at hbF ⊢
          rw [hxb compacts0 hc h0 hbF]
          cases b with
          | var w => simp only [bne_iff_ne] at hpat; simp [beq_false_of_ne hpat]
          | _ => simp only [Bool.not_eq_true'] at hpat; simp [hpat]
        | some e' =>
          cases e' with
          | var u =>
            simp only [hm, Bool.or_true] at hbF ⊢
            rw [hxb _ true (fun h => by cases h) hbF]
            cases b with
            | var w => simp only [bne_iff_ne] at hpat; simp [beq_false_of_ne hpat]
            | _ => simp only [Bool.not_eq_true'] at hpat; simp [hpat]
          | _ =>
            simp only [hm, Bool.or_false] at hbF ⊢
            rw [hxb compacts0 hc h0 hbF]
            cases b with
            | var w => simp only [bne_iff_ne] at hpat; simp [beq_false_of_ne hpat]
            | _ => simp only [Bool.not_eq_true'] at hpat; simp [hpat]
      | _ =>
        simp only [matchCompactU32, Bool.or_false] at hbF ⊢
        have hbEq := hxb compacts0 hc h0 hbF
        dsimp only [compacts0] at hbEq ⊢
        simp only [hbEq]
        cases b with
        | var w => simp only [bne_iff_ne] at hpat; simp [beq_false_of_ne hpat]
        | _ => simp only [Bool.not_eq_true'] at hpat; simp [hpat]
    | _ =>
      simp only [Bool.or_false] at hbF
      have hbEq := hxb compacts0 hc h0 hbF
      dsimp only [compacts0] at hbEq ⊢
      simp only [hbEq]
  | .matchValue s arms, compacts, hc, hhc, h => by
    simp only [isSimpFixed, Bool.and_eq_true] at h
    obtain ⟨⟨hsF, haF⟩, hsc⟩ := h
    have hsEq := simpExpr_eq_self_of_isSimpFixed fuel s compacts hc hhc hsF
    have haEq := simpArms_eq_self_of_isSimpFixed fuel arms compacts hc hhc haF
    rw [simpExpr.eq_def]
    dsimp only
    rw [hsEq]
    cases fuel with
    | zero => simp only [haEq]
    | succ fuel' =>
      cases s with
      | var _ => simp [haEq]
      | construct _ targs _ _ =>
        cases targs with
        | none => simp [haEq]
        | some ts =>
          cases ts with
          | nil => simp at hsc
          | cons _ _ => simp [haEq]
      | _ => simp [haEq]

private theorem simpExprList_eq_self_of_isSimpFixed (fuel : Nat) :
    ∀ (xs : List Expr) (compacts : AliasMap) (hc : Bool),
      (hc = false → compacts = []) →
      isSimpFixedList hc xs = true →
      simpExprList fuel [] [] compacts xs = xs
  | [], _, _, _, _ => by simp [simpExprList]
  | x :: xs, compacts, hc, hhc, h => by
    simp only [isSimpFixedList, Bool.and_eq_true] at h
    simp only [simpExprList, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h.1,
      simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h.2]

private theorem simpArms_eq_self_of_isSimpFixed (fuel : Nat) :
    ∀ (arms : List (Pat × Expr)) (compacts : AliasMap) (hc : Bool),
      (hc = false → compacts = []) →
      isSimpFixedArms hc arms = true →
      simpArms fuel [] [] compacts arms = arms
  | [], _, _, _, _ => by simp [simpArms]
  | (p, b) :: rest, compacts, hc, hhc, h => by
    simp only [isSimpFixedArms, Bool.and_eq_true] at h
    have hsh : shadowMaps (patBoundVars p) [] [] compacts =
        ([], [], compacts.filter fun q => !(patBoundVars p).contains q.1 && !(patBoundVars p).contains q.2) := by
      simp [shadowMaps]
    rw [simpArms, hsh]
    dsimp only
    rw [simpExpr_eq_self_of_isSimpFixed fuel b _ hc (fun hf => by rw [hhc hf]; rfl) h.1,
      simpArms_eq_self_of_isSimpFixed fuel rest compacts hc hhc h.2]

end

private theorem isFixedHelperB_eq_of_isSimpFixed {f : Fn} (h : isSimpFixed false f.body = true) :
    isFixedHelperB f = noInlinableCalls f.body := by
  unfold isFixedHelperB
  rw [simpExpr_eq_self_of_isSimpFixed 16 f.body [] false (fun _ => rfl) h,
      simpExpr_eq_self_of_isSimpFixed 32 f.body [] false (fun _ => rfl) h]
  simp

private theorem isFixedHelperCheck_eq_of_isSimpFixed {f : Fn} (h : isSimpFixed false f.body = true) :
    isFixedHelperCheck f = noInlinableCalls f.body := by
  unfold isFixedHelperCheck
  rw [simpExpr_eq_self_of_isSimpFixed 16 f.body [] false (fun _ => rfl) h,
      simpExpr_eq_self_of_isSimpFixed 32 f.body [] false (fun _ => rfl) h]
  simp

mutual

/-- Structurally recursive predicate guaranteeing `flattenLets fuel e = e` for all `fuel`. -/
private def noNestedLet : Expr → Bool
  | .letValue _ (.letValue _ _ _) _ => false
  | .letValue _ x b => noNestedLet x && noNestedLet b
  | .matchValue s arms => noNestedLet s && noNestedLetArms arms
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => noNestedLetList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => noNestedLet x
  | .binary _ x y => noNestedLet x && noNestedLet y
  | .literal _ | .var _ | .global _ _ | .control _ _ => true

private def noNestedLetList : List Expr → Bool
  | [] => true
  | x :: xs => noNestedLet x && noNestedLetList xs

private def noNestedLetArms : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => noNestedLet b && noNestedLetArms rest

end

mutual

private theorem flattenLets_eq_self_of_noNestedLet (fuel : Nat) :
    ∀ e : Expr, noNestedLet e = true → flattenLets fuel e = e
  | .letValue _ (.letValue _ _ _) _, h => by simp [noNestedLet] at h
  | .letValue p x b, h => by
    have hne : ∀ p1 x1 b1, x ≠ .letValue p1 x1 b1 := by
      rintro p1 x1 b1 rfl; simp [noNestedLet] at h
    have hx : noNestedLet x = true := by
      cases x <;> simp_all [noNestedLet]
    have hb : noNestedLet b = true := by
      cases x <;> simp_all [noNestedLet]
    have hfl : flattenLets fuel (.letValue p x b) = .letValue p (flattenLets fuel x) (flattenLets fuel b) := by
      cases x with
      | letValue p1 x1 b1 => exact False.elim (hne p1 x1 b1 rfl)
      | _ => rw [flattenLets.eq_def]
    rw [hfl, flattenLets_eq_self_of_noNestedLet fuel x hx, flattenLets_eq_self_of_noNestedLet fuel b hb]
  | .matchValue s arms, h => by
    simp only [noNestedLet, Bool.and_eq_true] at h
    rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel s h.1,
      flattenLetsArms_eq_self_of_noNestedLet fuel arms h.2]
  | .tuple xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .array xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .construct _ _ _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .constructAs _ _ _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .record _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .update _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .builtin _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .call _ _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .repeat x _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .index x _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .slice x _ _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .member x _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .project x _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .store x, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .load x, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .hint _ x _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .neg x, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .binary _ x y, h => by
    simp only [noNestedLet, Bool.and_eq_true] at h
    rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h.1,
      flattenLets_eq_self_of_noNestedLet fuel y h.2]
  | .literal _, _ => by simp [flattenLets]
  | .var _, _ => by simp [flattenLets]
  | .global _ _, _ => by simp [flattenLets]
  | .control _ _, _ => by simp [flattenLets]

private theorem flattenLetsList_eq_self_of_noNestedLet (fuel : Nat) :
    ∀ xs : List Expr, noNestedLetList xs = true → flattenLetsList fuel xs = xs
  | [], _ => by rw [flattenLetsList]
  | x :: xs, h => by
    simp only [noNestedLetList, Bool.and_eq_true] at h
    rw [flattenLetsList, flattenLets_eq_self_of_noNestedLet fuel x h.1,
      flattenLetsList_eq_self_of_noNestedLet fuel xs h.2]

private theorem flattenLetsArms_eq_self_of_noNestedLet (fuel : Nat) :
    ∀ arms : List (Pat × Expr), noNestedLetArms arms = true → flattenLetsArms fuel arms = arms
  | [], _ => by rw [flattenLetsArms]
  | (_, b) :: rest, h => by
    simp only [noNestedLetArms, Bool.and_eq_true] at h
    rw [flattenLetsArms, flattenLets_eq_self_of_noNestedLet fuel b h.1,
      flattenLetsArms_eq_self_of_noNestedLet fuel rest h.2]

end

/-! ### Symbolic `optimizeFns` & `pruneUnreachable` Reduction for the Concrete Witness -/

private def witnessF0Inlined : Fn :=
  { witnessFusedRootFn with
    body :=
      Lower.letE "ux" (Lower.callE "u32_of_field" [Lower.vE "x"]) <|
      Lower.letE "uy" (Lower.callE "u32_of_field" [Lower.vE "y"]) <|
      Lower.letE "uz" (Lower.callE "u32_of_field" [Lower.vE "z"]) <|
      Lower.letE "s"
        (Lower.callE "UInt32::add"
          [Lower.callE "UInt32::add" [Lower.vE "ux", Lower.vE "uy"], Lower.vE "uz"]) <|
      Lower.callE "UInt32::compact_field" [Lower.callE "UInt32::compact" [Lower.vE "s"]] }

private def witnessF0RawBody : Expr :=
  Lower.letE "ux" (Lower.callE "u32_of_field" [Lower.vE "x"]) <|
  Lower.letE "uy" (Lower.callE "u32_of_field" [Lower.vE "y"]) <|
  Lower.letE "uz" (Lower.callE "u32_of_field" [Lower.vE "z"]) <|
  Lower.letE "s"
    (Lower.letE "_i0_a" (Lower.vE "ux") <|
     Lower.letE "_i0_b" (Lower.vE "uy") <|
     Lower.letE "_i0_c" (Lower.vE "uz") <|
     Lower.callE "UInt32::add"
       [Lower.callE "UInt32::add" [Lower.vE "_i0_a", Lower.vE "_i0_b"],
        Lower.vE "_i0_c"]) <|
  Lower.callE "UInt32::compact_field" [Lower.callE "UInt32::compact" [Lower.vE "s"]]

private theorem witnessF0_raw_simp :
    simpExpr 32 [] [] [] witnessF0RawBody = witnessF0Inlined.body := by
  simp [witnessF0RawBody, witnessF0Inlined, witnessFusedRootFn, Lower.letE, Lower.callE, Lower.vE,
    simpExpr, simpExprList, resolveAlias, shadowMaps, patBoundVars, matchCompactU32,
    isPureCtorOrVar, hasBoundVar, hasBoundVarList, hasFreeVar, hasFreeVarList]
  decide

private theorem buildInlineMapPure_cons_true (f : Fn) (tl : List Fn)
    (h : (f.isInline && f.typeParams.isEmpty && (f.name.startsWith "f" || f.name.startsWith "j") &&
          !Lower.hasDoubleColon f.name.toList && Lower.allDistinct (f.params.map Prod.fst) &&
          !callsAny [f.name] f.body) = true) :
    buildInlineMapPure (f :: tl) = (f.name, f) :: buildInlineMapPure tl := by
  unfold buildInlineMapPure
  rw [List.filterMap_cons, h]
  rfl

private theorem buildInlineMapPure_cons_false (f : Fn) (tl : List Fn)
    (h : (f.isInline && f.typeParams.isEmpty && (f.name.startsWith "f" || f.name.startsWith "j") &&
          !Lower.hasDoubleColon f.name.toList && Lower.allDistinct (f.params.map Prod.fst) &&
          !callsAny [f.name] f.body) = false) :
    buildInlineMapPure (f :: tl) = buildInlineMapPure tl := by
  unfold buildInlineMapPure
  rw [List.filterMap_cons, h]
  rfl

private theorem buildInlineMapPure_witnessOrig :
    buildInlineMapPure witnessOrigFns = [("f1", witnessInlineAddFn)] := by
  unfold witnessOrigFns
  rw [buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_true _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel)]
  rfl

private theorem buildInlineMapPure_witnessR1 :
    buildInlineMapPure [witnessParamsEntryFn, witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn] =
      [("f1", witnessInlineAddFn)] := by
  rw [buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_true _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel)]
  rfl

private theorem witness_bim_eq : buildInlineMap witnessOrigFns = [("f1", witnessInlineAddFn)] := by
  rw [buildInlineMap_eq_pure (by decide +kernel), buildInlineMapPure_witnessOrig]

private theorem witness_round1_pure :
    inlineAndFoldOncePure witnessOrigFns 0 =
      ([witnessParamsEntryFn, witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn], 1) := by
  unfold inlineAndFoldOncePure
  rw [buildInlineMapPure_witnessOrig]
  dsimp only [witnessOrigFns, List.isEmpty, Bool.false_eq_true, ↓reduceIte, List.foldl]
  have hP : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessParamsEntryFn.name)
      [("f1", witnessInlineAddFn)]) witnessParamsEntryFn.body).run 0 =
      (witnessParamsEntryFn.body, 0) := rfl
  have hF0run : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessFusedRootFn.name)
      [("f1", witnessInlineAddFn)]) witnessFusedRootFn.body).run 0 =
      (witnessF0RawBody, 1) := rfl
  have hF1 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessInlineAddFn.name)
      [("f1", witnessInlineAddFn)]) witnessInlineAddFn.body).run 1 =
      (witnessInlineAddFn.body, 1) := rfl
  have hU32 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != u32OfFieldFn.name)
      [("f1", witnessInlineAddFn)]) u32OfFieldFn.body).run 1 =
      (u32OfFieldFn.body, 1) := rfl
  have hPsimp : simpExpr 32 [] [] [] witnessParamsEntryFn.body = witnessParamsEntryFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hF1simp : simpExpr 32 [] [] [] witnessInlineAddFn.body = witnessInlineAddFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hU32simp : simpExpr 32 [] [] [] u32OfFieldFn.body = u32OfFieldFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  rw [hP]; dsimp only
  rw [hF0run]; dsimp only
  rw [hF1]; dsimp only
  rw [hU32]; dsimp only
  rw [hPsimp, witnessF0_raw_simp, hF1simp, hU32simp]
  rfl

private theorem witness_round2_pure (c : Nat) :
    inlineAndFoldOncePure [witnessParamsEntryFn, witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn] c =
      ([witnessParamsEntryFn, witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn], c) := by
  unfold inlineAndFoldOncePure
  rw [buildInlineMapPure_witnessR1]
  dsimp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte, List.foldl]
  have hP : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessParamsEntryFn.name)
      [("f1", witnessInlineAddFn)]) witnessParamsEntryFn.body).run c =
      (witnessParamsEntryFn.body, c) := rfl
  have hF0 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessF0Inlined.name)
      [("f1", witnessInlineAddFn)]) witnessF0Inlined.body).run c =
      (witnessF0Inlined.body, c) := rfl
  have hF1 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessInlineAddFn.name)
      [("f1", witnessInlineAddFn)]) witnessInlineAddFn.body).run c =
      (witnessInlineAddFn.body, c) := rfl
  have hU32 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != u32OfFieldFn.name)
      [("f1", witnessInlineAddFn)]) u32OfFieldFn.body).run c =
      (u32OfFieldFn.body, c) := rfl
  have hPsimp : simpExpr 32 [] [] [] witnessParamsEntryFn.body = witnessParamsEntryFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hF0simp : simpExpr 32 [] [] [] witnessF0Inlined.body = witnessF0Inlined.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hF1simp : simpExpr 32 [] [] [] witnessInlineAddFn.body = witnessInlineAddFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hU32simp : simpExpr 32 [] [] [] u32OfFieldFn.body = u32OfFieldFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  rw [hP]; dsimp only
  rw [hF0]; dsimp only
  rw [hF1]; dsimp only
  rw [hU32]; dsimp only
  rw [hPsimp, hF0simp, hF1simp, hU32simp]
  rfl

private theorem witness_final_step_P :
    foldConstU32OfField (Peephole.rewriteExpr
      (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] witnessParamsEntryFn.body)))) =
      witnessParamsEntryFn.body := by
  have hs := simpExpr_eq_self_of_isSimpFixed 32 witnessParamsEntryFn.body [] false (fun _ => rfl) (by decide +kernel)
  have hf := flattenLets_eq_self_of_noNestedLet 4096 witnessParamsEntryFn.body (by decide +kernel)
  rw [hs, hf, hs]; rfl

private theorem witness_final_step_F0 :
    foldConstU32OfField (Peephole.rewriteExpr
      (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] witnessF0Inlined.body)))) =
      witnessOptF0.body := by
  have hs := simpExpr_eq_self_of_isSimpFixed 32 witnessF0Inlined.body [] false (fun _ => rfl) (by decide +kernel)
  have hf := flattenLets_eq_self_of_noNestedLet 4096 witnessF0Inlined.body (by decide +kernel)
  rw [hs, hf, hs]; rfl

private theorem witness_final_step_F1 :
    foldConstU32OfField (Peephole.rewriteExpr
      (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] witnessInlineAddFn.body)))) =
      witnessOptF1.body := by
  have hs := simpExpr_eq_self_of_isSimpFixed 32 witnessInlineAddFn.body [] false (fun _ => rfl) (by decide +kernel)
  have hf := flattenLets_eq_self_of_noNestedLet 4096 witnessInlineAddFn.body (by decide +kernel)
  rw [hs, hf, hs]; rfl

private theorem witness_final_step_U32 :
    foldConstU32OfField (Peephole.rewriteExpr
      (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] u32OfFieldFn.body)))) =
      u32OfFieldFn.body := by
  have hs := simpExpr_eq_self_of_isSimpFixed 32 u32OfFieldFn.body [] false (fun _ => rfl) (by decide +kernel)
  have hf := flattenLets_eq_self_of_noNestedLet 4096 u32OfFieldFn.body (by decide +kernel)
  rw [hs, hf, hs]; rfl

private theorem witness_opt_eq : optimizeFns witnessOrigFns = witnessOptFns := by
  have hp : optimizeFns witnessOrigFns = optimizeFnsPure witnessOrigFns :=
    optimizeFns_eq_pure
      rfl
      (by decide +kernel)
      (by rw [witness_round1_pure]; rfl)
      (by rw [witness_round1_pure]; decide +kernel)
      (by rw [witness_round1_pure]; dsimp only; rw [witness_round2_pure]; rfl)
      (by rw [witness_round1_pure]; dsimp only; rw [witness_round2_pure]; decide +kernel)
  rw [hp]
  unfold optimizeFnsPure
  rw [witness_round1_pure]; dsimp only
  rw [witness_round2_pure]; dsimp only
  rw [witness_round2_pure]; dsimp only [List.map]
  rw [witness_final_step_P, witness_final_step_F0, witness_final_step_F1, witness_final_step_U32]
  rfl

-- Exact same optimization on the 3-fn core `[f0, f1, u32_of_field]`:
private def witnessCore3 : List Fn :=
  [witnessFusedRootFn, witnessInlineAddFn, u32OfFieldFn]

private theorem buildInlineMapPure_witnessCore3 :
    buildInlineMapPure witnessCore3 = [("f1", witnessInlineAddFn)] := by
  unfold witnessCore3
  rw [buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_true _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel)]
  rfl

private theorem buildInlineMapPure_witnessCore3R1 :
    buildInlineMapPure [witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn] =
      [("f1", witnessInlineAddFn)] := by
  rw [buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_true _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel)]
  rfl

private theorem witnessCore3_round1_pure :
    inlineAndFoldOncePure witnessCore3 0 =
      ([witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn], 1) := by
  unfold inlineAndFoldOncePure
  rw [buildInlineMapPure_witnessCore3]
  dsimp only [witnessCore3, List.isEmpty, Bool.false_eq_true, ↓reduceIte, List.foldl]
  have hF0run : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessFusedRootFn.name)
      [("f1", witnessInlineAddFn)]) witnessFusedRootFn.body).run 0 =
      (witnessF0RawBody, 1) := rfl
  have hF1 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessInlineAddFn.name)
      [("f1", witnessInlineAddFn)]) witnessInlineAddFn.body).run 1 =
      (witnessInlineAddFn.body, 1) := rfl
  have hU32 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != u32OfFieldFn.name)
      [("f1", witnessInlineAddFn)]) u32OfFieldFn.body).run 1 =
      (u32OfFieldFn.body, 1) := rfl
  have hF1simp : simpExpr 32 [] [] [] witnessInlineAddFn.body = witnessInlineAddFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hU32simp : simpExpr 32 [] [] [] u32OfFieldFn.body = u32OfFieldFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  rw [hF0run]; dsimp only
  rw [hF1]; dsimp only
  rw [hU32]; dsimp only
  rw [witnessF0_raw_simp, hF1simp, hU32simp]
  rfl

private theorem witnessCore3_round2_pure (c : Nat) :
    inlineAndFoldOncePure [witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn] c =
      ([witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn], c) := by
  unfold inlineAndFoldOncePure
  rw [buildInlineMapPure_witnessCore3R1]
  dsimp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte, List.foldl]
  have hF0 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessF0Inlined.name)
      [("f1", witnessInlineAddFn)]) witnessF0Inlined.body).run c =
      (witnessF0Inlined.body, c) := rfl
  have hF1 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessInlineAddFn.name)
      [("f1", witnessInlineAddFn)]) witnessInlineAddFn.body).run c =
      (witnessInlineAddFn.body, c) := rfl
  have hU32 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != u32OfFieldFn.name)
      [("f1", witnessInlineAddFn)]) u32OfFieldFn.body).run c =
      (u32OfFieldFn.body, c) := rfl
  have hF0simp : simpExpr 32 [] [] [] witnessF0Inlined.body = witnessF0Inlined.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hF1simp : simpExpr 32 [] [] [] witnessInlineAddFn.body = witnessInlineAddFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hU32simp : simpExpr 32 [] [] [] u32OfFieldFn.body = u32OfFieldFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  rw [hF0]; dsimp only
  rw [hF1]; dsimp only
  rw [hU32]; dsimp only
  rw [hF0simp, hF1simp, hU32simp]
  rfl

private theorem witness_core_eq : coreFns witnessOrigFns = witnessCore3 := by
  unfold coreFns isVerbatimUnderOptimizePre
  rw [witness_bim_eq, witness_opt_eq]
  dsimp only
  have hcore : ∀ (s : List String),
      s = ["f0", "f1", "u32_of_field"] →
      witnessOrigFns.filter (fun f => s.contains f.name) = witnessCore3 := by
    rintro _ rfl; rfl
  exact hcore _ (by decide +kernel)

private def witnessMissingHelpers : List Fn :=
  [ checkU24Fn true, checkU56Fn true, split32_24Fn true, subBorrow56Fn true,
    mul56Fn, divmod56Fn, pow56LoopFn, pow56Fn, u32MulFn, u32ShrFn, u32ShlFn ]

private theorem witness_coreAug_eq :
    coreFnsAug witnessOrigFns = witnessCore3 ++ witnessMissingHelpers := by
  unfold coreFnsAug
  rw [witness_core_eq]
  rfl

private theorem witness_coreAug_opt_prefix :
    ∃ tail, optimizeFns (coreFnsAug witnessOrigFns) =
      [witnessOptF0, witnessOptF1, u32OfFieldFn] ++ tail ∧
      tail.map (·.name) = witnessMissingHelpers.map (·.name) := by
  rw [witness_coreAug_eq]
  have hno0 : noFJName witnessMissingHelpers = true := by decide +kernel
  have hni0 : witnessMissingHelpers.all (fun f => noInlinableCalls f.body) = true := by decide +kernel
  obtain ⟨y1, c1, hr1, hnm1, hno1, hni1⟩ := inlineAndFoldOncePure_append_noFJ (xs := witnessCore3) (c := 0) hno0 hni0
  rw [witnessCore3_round1_pure] at hr1
  dsimp only at hr1
  obtain ⟨y2, c2, hr2, hnm2, hno2, hni2⟩ := inlineAndFoldOncePure_append_noFJ
    (xs := [witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn]) (c := c1) hno1 hni1
  rw [witnessCore3_round2_pure c1] at hr2
  dsimp only at hr2
  obtain ⟨y3, c3, hr3, hnm3, _, _⟩ := inlineAndFoldOncePure_append_noFJ
    (xs := [witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn]) (c := c2) hno2 hni2
  rw [witnessCore3_round2_pure c2] at hr3
  dsimp only at hr3
  have hs1 : smallInlineCandB (witnessCore3 ++ witnessMissingHelpers) = true :=
    smallInlineCandB_append (by decide +kernel) (smallInlineCandB_of_noFJName hno0)
  have hs2 : smallInlineCandB (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).1 = true := by
    rw [hr1]; exact smallInlineCandB_append (by decide +kernel) (smallInlineCandB_of_noFJName hno1)
  have hs3 : smallInlineCandB (inlineAndFoldOncePure
      (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).1
      (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).2).1 = true := by
    rw [hr1]; dsimp only; rw [hr2]; exact smallInlineCandB_append (by decide +kernel) (smallInlineCandB_of_noFJName hno2)
  have hstep : ∀ (xs ys : List Fn) (c : Nat),
      hoistMatchTailCallsFns xs c = (xs, c) →
      ys.all (fun f => noInlinableCalls f.body) = true →
      hoistMatchTailCallsFns (xs ++ ys) c = (xs ++ ys, c) := by
    intro xs ys c hxs hys
    unfold hoistMatchTailCallsFns at hxs ⊢
    rw [List.foldl_append, hxs]
    exact hoistMatchTailCallsFns_eq_self_of_noInlinableCalls hys xs c
  have h0 : hoistMatchTailCallsFns (witnessCore3 ++ witnessMissingHelpers) 0 =
      (witnessCore3 ++ witnessMissingHelpers, 0) :=
    hstep witnessCore3 witnessMissingHelpers 0 rfl hni0
  have hCoreR1Hoist : ∀ (c : Nat),
      hoistMatchTailCallsFns [witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn] c =
        ([witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn], c) := fun c => by
    unfold hoistMatchTailCallsFns
    exact hoistMatchTailCallsFns_eq_self_of_noInlinableCalls (by decide +kernel) [] c
  have h1h : hoistMatchTailCallsFns
      (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).1
      (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).2 =
      inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0 := by
    rw [hr1]; exact hstep _ y1 c1 (hCoreR1Hoist c1) hni1
  have h2h : hoistMatchTailCallsFns
      (inlineAndFoldOncePure (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).1
        (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).2).1
      (inlineAndFoldOncePure (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).1
        (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).2).2 =
      inlineAndFoldOncePure (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).1
        (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).2 := by
    rw [hr1]; dsimp only; rw [hr2]; exact hstep _ y2 c2 (hCoreR1Hoist c2) hni2
  rw [optimizeFns_eq_pure h0 hs1 h1h hs2 h2h hs3]
  unfold optimizeFnsPure
  rw [hr1]; dsimp only
  rw [hr2]; dsimp only
  rw [hr3]; simp only [List.map_append, List.map]
  rw [witness_final_step_F0, witness_final_step_F1, witness_final_step_U32]
  refine ⟨_, rfl, ?_⟩
  simp only [List.map_map]
  have hcomp : ((fun x : Fn => x.name) ∘ fun f : Fn =>
      { f with body := foldConstU32OfField (Peephole.rewriteExpr
          (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] f.body)))) }) =
      fun x : Fn => x.name := rfl
  rw [hcomp, hnm3, hnm2, hnm1]

-- Symbolic `pruneUnreachable` proof avoiding `opaque String.hash`:
private theorem foldl_step_noop {fnMap : Std.HashMap String Fn}
    {vis : Std.HashSet String} {w : List String} {l : List String}
    (h : ∀ g ∈ l, (vis.contains g || !fnMap.contains g) = true) :
    l.foldl (fun (x : Std.HashSet String × List String) g =>
      if x.1.contains g || !fnMap.contains g then (x.1, x.2) else (x.1.insert g, g :: x.2)) (vis, w) =
      (vis, w) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, h hd List.mem_cons_self, ↓reduceIte]
    exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)

private theorem foldl_step_unique {fnMap : Std.HashMap String Fn}
    {vis : Std.HashSet String} {w : List String} {l : List String} {g0 : String}
    (hdist : l.Pairwise (fun a b => (a == b) = false))
    (hmem : g0 ∈ l) (hnv : vis.contains g0 = false) (hfn : fnMap.contains g0 = true)
    (hoth : ∀ g ∈ l, g ≠ g0 → (vis.contains g || !fnMap.contains g) = true) :
    l.foldl (fun (x : Std.HashSet String × List String) g =>
      if x.1.contains g || !fnMap.contains g then (x.1, x.2) else (x.1.insert g, g :: x.2)) (vis, w) =
      (vis.insert g0, g0 :: w) := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hdist
    simp only [List.foldl_cons]
    by_cases hhd : hd = g0
    · subst hhd
      simp only [hnv, hfn, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      apply foldl_step_noop
      intro g hg
      have hne : g ≠ hd := fun heq => by
        have := hdist.1 g hg; simp [heq] at this
      have ho := hoth g (List.mem_cons_of_mem _ hg) hne
      simp only [Std.HashSet.contains_insert]
      rcases Bool.or_eq_true_iff.mp ho with h1 | h2
      · simp [h1]
      · simp [h2]
    · have ho := hoth hd List.mem_cons_self hhd
      simp only [ho, ↓reduceIte]
      have hmem2 : g0 ∈ tl := (List.mem_cons.mp hmem).resolve_left (Ne.symm hhd)
      exact ih hdist.2 hmem2 (fun g hg hne => hoth g (List.mem_cons_of_mem _ hg) hne)

private theorem witness_pruned_eq :
    pruneUnreachable witnessRoots (optimizeFns witnessOrigFns) = witnessPrunedFns := by
  rw [witness_opt_eq]
  unfold pruneUnreachable witnessRoots witnessOptFns
  dsimp only [List.foldl, List.length]
  have hempty : ∀ k : String, (({} : Std.HashMap String Fn).contains k) = false := fun _ =>
    Std.HashMap.contains_emptyWithCapacity
  have hnmP : witnessParamsEntryFn.name = "params_entry" := rfl
  have hnmF0 : witnessOptF0.name = "f0" := rfl
  have hnmF1 : witnessOptF1.name = "f1" := rfl
  have hnmU32 : u32OfFieldFn.name = "u32_of_field" := rfl
  simp only [hnmP, hnmF0, hnmF1, hnmU32, hempty, Std.HashMap.contains_insert,
    Bool.false_eq_true, Bool.or_false, ↓reduceIte, String.reduceBEq]
  -- Step 1: pop "params_entry" → pushes "f0"
  unfold pruneUnreachable.go
  simp only [Std.HashMap.getElem?_insert, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rw [Std.HashSet.fold_eq_foldl_toList]
  have hstep1 :
      ∀ (fnMap : Std.HashMap String Fn) (vis : Std.HashSet String) (w : List String)
        (calls : Std.HashSet String),
        calls = ((({} : Std.HashSet String).insert "IxVMIO::read_tag").insert "f0") →
        vis.contains "f0" = false → fnMap.contains "f0" = true →
        fnMap.contains "IxVMIO::read_tag" = false →
        calls.toList.foldl (fun (x : Std.HashSet String × List String) g =>
          if x.1.contains g || !fnMap.contains g then (x.1, x.2) else (x.1.insert g, g :: x.2)) (vis, w) =
          (vis.insert "f0", "f0" :: w) := by
    intro fnMap vis w calls hc hnv hfn hnr
    subst hc
    refine foldl_step_unique Std.HashSet.distinct_toList ?_ hnv hfn ?_
    · rw [Std.HashSet.mem_toList]; simp
    · intro g hg hne
      rw [Std.HashSet.mem_toList] at hg
      simp only [Std.HashSet.mem_insert, EmptyCollection.emptyCollection,
        Std.HashSet.not_mem_emptyWithCapacity, beq_iff_eq, or_false] at hg
      rcases hg with rfl | rfl
      · exact False.elim (hne rfl)
      · simp [hnr]
  rw [hstep1]
  · -- Step 2: pop "f0" → pushes "u32_of_field"
    unfold pruneUnreachable.go
    simp only [Std.HashMap.getElem?_insert, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [Std.HashSet.fold_eq_foldl_toList]
    have hstep2 :
        ∀ (fnMap : Std.HashMap String Fn) (vis : Std.HashSet String) (w : List String)
          (calls : Std.HashSet String),
          calls = (((((({} : Std.HashSet String).insert "u32_of_field").insert "u32_of_field").insert
            "u32_of_field").insert "UInt32::add3").insert "UInt32::compact_field").insert "UInt32::compact" →
          vis.contains "u32_of_field" = false → fnMap.contains "u32_of_field" = true →
          fnMap.contains "UInt32::add3" = false →
          fnMap.contains "UInt32::compact_field" = false →
          fnMap.contains "UInt32::compact" = false →
          calls.toList.foldl (fun (x : Std.HashSet String × List String) g =>
            if x.1.contains g || !fnMap.contains g then (x.1, x.2) else (x.1.insert g, g :: x.2)) (vis, w) =
            (vis.insert "u32_of_field", "u32_of_field" :: w) := by
      intro fnMap vis w calls hc hnv hfn ha hcf hcm
      subst hc
      refine foldl_step_unique Std.HashSet.distinct_toList ?_ hnv hfn ?_
      · rw [Std.HashSet.mem_toList]; simp
      · intro g hg hne
        rw [Std.HashSet.mem_toList] at hg
        simp only [Std.HashSet.mem_insert, EmptyCollection.emptyCollection,
          Std.HashSet.not_mem_emptyWithCapacity, beq_iff_eq, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hcm]
        · simp [hcf]
        · simp [ha]
        · exact False.elim (hne rfl)
        · exact False.elim (hne rfl)
        · exact False.elim (hne rfl)
    rw [hstep2]
    · -- Step 3: pop "u32_of_field" → pushes nothing
      unfold pruneUnreachable.go
      simp only [Std.HashMap.getElem?_insert, String.reduceBEq, ↓reduceIte]
      rw [Std.HashSet.fold_eq_foldl_toList]
      have hstep3 :
          ∀ (fnMap : Std.HashMap String Fn) (vis : Std.HashSet String) (w : List String)
            (calls : Std.HashSet String),
            calls = (((((({} : Std.HashSet String).insert "UInt32::from_fields").insert
              "UInt32::from_fields").insert "UInt32::compact_field").insert
              "UInt32::compact").insert "UInt32::compact_field").insert "UInt32::compact" →
            fnMap.contains "UInt32::from_fields" = false →
            fnMap.contains "UInt32::compact_field" = false →
            fnMap.contains "UInt32::compact" = false →
            calls.toList.foldl (fun (x : Std.HashSet String × List String) g =>
              if x.1.contains g || !fnMap.contains g then (x.1, x.2) else (x.1.insert g, g :: x.2)) (vis, w) =
              (vis, w) := by
        intro fnMap vis w calls hc hff hcf hcm
        subst hc
        refine foldl_step_noop fun g hg => ?_
        rw [Std.HashSet.mem_toList] at hg
        simp only [Std.HashSet.mem_insert, EmptyCollection.emptyCollection,
          Std.HashSet.not_mem_emptyWithCapacity, beq_iff_eq, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hff, hcf, hcm]
      rw [hstep3]
      · -- Step 4: work = [] → terminate & filter!
        unfold pruneUnreachable.go
        simp only [List.filter, hnmP, hnmF0, hnmF1, hnmU32, Std.HashSet.contains_insert,
          EmptyCollection.emptyCollection, Std.HashSet.contains_emptyWithCapacity,
          String.reduceBEq, Bool.or_false, Bool.false_or]
        rfl
      · rfl
      · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
          Std.HashMap.contains_emptyWithCapacity]
      · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
          Std.HashMap.contains_emptyWithCapacity]
      · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
          Std.HashMap.contains_emptyWithCapacity]
    · rfl
    · simp [Std.HashSet.contains_insert, EmptyCollection.emptyCollection,
        Std.HashSet.contains_emptyWithCapacity]
    · simp [Std.HashMap.contains_insert]
    · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
        Std.HashMap.contains_emptyWithCapacity]
    · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
        Std.HashMap.contains_emptyWithCapacity]
    · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
        Std.HashMap.contains_emptyWithCapacity]
  · rfl
  · simp [Std.HashSet.contains_insert, EmptyCollection.emptyCollection,
      Std.HashSet.contains_emptyWithCapacity]
  · simp [Std.HashMap.contains_insert]
  · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
      Std.HashMap.contains_emptyWithCapacity]

-- Symbolic transfer helpers avoiding 65,536-row table expansion during kernel proofs:
private theorem findFunction?_append_left {F : Type}
    (xs ys : List (Aiur.Generic.Function F)) (nm : String) {f : Aiur.Generic.Function F}
    (h : xs.find? (fun g => g.name == nm) = some f) :
    (xs ++ ys).find? (fun g => g.name == nm) = some f := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hhd : (hd.name == nm)
    · rw [hhd] at h; exact ih h
    · rw [hhd] at h; exact h

private theorem findFunction?_append_right {F : Type}
    (xs ys : List (Aiur.Generic.Function F)) (nm : String)
    (h : nm ∉ xs.map (·.name)) :
    (xs ++ ys).find? (fun g => g.name == nm) = ys.find? (fun g => g.name == nm) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, List.find?_cons, beq_false_of_ne (Ne.symm h.1)]
    exact ih h.2

private theorem findFunction?_none_of_not_mem {F : Type}
    {xs : List (Aiur.Generic.Function F)} {nm : String}
    (h : nm ∉ xs.map (·.name)) :
    xs.find? (fun g => g.name == nm) = none := by
  rw [List.find?_eq_none]
  intro g hg
  have hne : g.name ≠ nm := fun heq => h (heq ▸ List.mem_map_of_mem hg)
  simp [beq_false_of_ne hne]

private theorem checkNoFunction_eq_of_none {F : Type} [DecidableEq F]
    {s1 s2 : Generic.Source F} {nm : String}
    (hnd : nm.toList.head? ≠ some '$')
    (h1 : s1.program.findFunction? nm = none)
    (h2 : s2.program.findFunction? nm = none) :
    World.checkNoFunction s1 nm = World.checkNoFunction s2 nm := by
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c cs => rw [hl] at hnd; simp [show c ≠ '$' by simpa using hnd]
  unfold World.checkNoFunction Program.sourceFunction?
  rw [hsym]
  simp [Except.toOption, bind, Option.bind, h1, h2]

private theorem checkNoFunction_of_none {F : Type} [DecidableEq F]
    {s : Generic.Source F} {nm : String}
    (hnd : nm.toList.head? ≠ some '$')
    (h1 : s.program.findFunction? nm = none) :
    World.checkNoFunction s nm = true := by
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c cs => rw [hl] at hnd; simp [show c ≠ '$' by simpa using hnd]
  unfold World.checkNoFunction Program.sourceFunction?
  rw [hsym]
  simp [Except.toOption, bind, Option.bind, h1]

private theorem witness_u32Lib_findFunction? (nm : String)
    (hmem : nm ∈ ((u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32).map (·.name)) :
    witnessSourceGoldilocks.program.findFunction? nm =
      (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).program.findFunction? nm := by
  let libs := (u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32
  have hsplit : (u32SpecWitnessProgram U32.Goldilocks.F).functions =
      libs ++ (u32SpecWitnessProgram U32.Goldilocks.F).functions.drop 32 :=
    (List.take_append_drop 32 _).symm
  obtain ⟨f, hfLibs, hfnm⟩ := List.mem_map.mp hmem
  have hsome : ∃ f0, libs.find? (fun g => g.name == nm) = some f0 := by
    cases hfd : libs.find? (fun g => g.name == nm) with
    | some f0 => exact ⟨f0, rfl⟩
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfd f hfLibs
      simp [hfnm] at hnone
  obtain ⟨f0, hf0⟩ := hsome
  unfold Generic.Program.findFunction?
  change (libs ++ ([witnessIxVMReadTagFn U32.Goldilocks.F,
    witnessVerifyClaimFn U32.Goldilocks.F] ++ _)).find? (fun g => g.name == nm) = _
  rw [show (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).program.functions =
      libs ++ (u32SpecWitnessProgram U32.Goldilocks.F).functions.drop 32 from hsplit]
  rw [findFunction?_append_left libs _ nm hf0, findFunction?_append_left libs _ nm hf0]

private theorem witness_u32LibNames :
    ((u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32).map (·.name) =
      ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field"] := rfl

private theorem witnessSourceGoldilocks_fnNames :
    witnessSourceGoldilocks.program.functions.map (·.name) =
      ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field",
       "IxVMIO::read_tag", "IxVM::verify_claim",
       "Prog::params_entry", "Prog::f0", "Prog::u32_of_field"] := by
  change (((u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32 ++
      [witnessIxVMReadTagFn U32.Goldilocks.F, witnessVerifyClaimFn U32.Goldilocks.F]) ++
      witnessPrunedFns.map (mkWitnessProgFn' U32.Goldilocks.F)).map (·.name) = _
  simp only [List.map_append, witness_u32LibNames]
  rfl

private theorem witnessSourceGoldilocks_tables_ok :
    World.checkTables witnessSourceGoldilocks = true := by
  have href := u32SpecWitnessSource_check fieldCompatible64_goldilocks
  simp only [checkU32WorldSpec, checkTypedTier, Bool.and_eq_true] at href
  have ht := href.1.1.1.1
  have hnames := witnessSourceGoldilocks_fnNames
  have hRefNames : (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).program.functions.map (·.name) =
      ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field",
       "Prog::check_u24", "Prog::check_u56", "Prog::split_32_24", "Prog::sub_borrow_56",
       "Prog::mul_56", "Prog::divmod_56", "Prog::pow_56_loop", "Prog::pow_56",
       "Prog::u32_mul", "Prog::u32_of_field", "Prog::u32_shr", "Prog::u32_shl"] := rfl
  have hnf1 : World.checkNoFunction witnessSourceGoldilocks "UInt8::range_pair" =
      World.checkNoFunction (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks) "UInt8::range_pair" :=
    checkNoFunction_eq_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [hnames]; decide))
      (findFunction?_none_of_not_mem (by rw [hRefNames]; decide))
  have hnf2 : World.checkNoFunction witnessSourceGoldilocks "UInt8::raw_xor" =
      World.checkNoFunction (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks) "UInt8::raw_xor" :=
    checkNoFunction_eq_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [hnames]; decide))
      (findFunction?_none_of_not_mem (by rw [hRefNames]; decide))
  have hnf3 : World.checkNoFunction witnessSourceGoldilocks "UInt8::raw_sum_byte" =
      World.checkNoFunction (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks) "UInt8::raw_sum_byte" :=
    checkNoFunction_eq_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [hnames]; decide))
      (findFunction?_none_of_not_mem (by rw [hRefNames]; decide))
  unfold World.checkTables at ht ⊢
  rw [hnf1, hnf2, hnf3]
  exact ht

private theorem witnessSourceGoldilocks_extraTables_ok :
    checkU32ExtraTables witnessSourceGoldilocks = true := by
  have href := u32SpecWitnessSource_check fieldCompatible64_goldilocks
  simp only [checkU32WorldSpec, Bool.and_eq_true] at href
  have he := href.1.1.2
  have hnames := witnessSourceGoldilocks_fnNames
  have hRefNames : (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).program.functions.map (·.name) =
      ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field",
       "Prog::check_u24", "Prog::check_u56", "Prog::split_32_24", "Prog::sub_borrow_56",
       "Prog::mul_56", "Prog::divmod_56", "Prog::pow_56_loop", "Prog::pow_56",
       "Prog::u32_mul", "Prog::u32_of_field", "Prog::u32_shr", "Prog::u32_shl"] := rfl
  have hnf4 : World.checkNoFunction witnessSourceGoldilocks "UInt8::raw_xor_split4" =
      World.checkNoFunction (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks) "UInt8::raw_xor_split4" :=
    checkNoFunction_eq_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [hnames]; decide))
      (findFunction?_none_of_not_mem (by rw [hRefNames]; decide))
  have hnf7 : World.checkNoFunction witnessSourceGoldilocks "UInt8::raw_xor_split7" =
      World.checkNoFunction (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks) "UInt8::raw_xor_split7" :=
    checkNoFunction_eq_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [hnames]; decide))
      (findFunction?_none_of_not_mem (by rw [hRefNames]; decide))
  unfold checkU32ExtraTables at he ⊢
  rw [hnf4, hnf7]
  exact he

private theorem witness_find_lib (nm : String)
    (h : nm ∈ ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field"]) :
    witnessSourceGoldilocks.program.findFunction? nm =
      (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).program.findFunction? nm :=
  witness_u32Lib_findFunction? nm (witness_u32LibNames.symm ▸ h)

private theorem witnessSourceGoldilocks_u32Fns_ok :
    TypedWorld.checkU32Functions witnessSourceGoldilocks = true := by
  have href := u32SpecWitnessSource_check fieldCompatible64_goldilocks
  simp only [checkU32WorldSpec, checkTypedTier, Bool.and_eq_true] at href
  have hu := href.1.1.1.2
  unfold TypedWorld.checkU32Functions at hu ⊢
  dsimp only at hu ⊢
  rw [witness_find_lib "UInt8::to_field" (by decide),
      witness_find_lib "UInt8::from_fields" (by decide),
      witness_find_lib "UInt8::raw_and" (by decide),
      witness_find_lib "UInt8::raw_or" (by decide),
      witness_find_lib "UInt8::and" (by decide),
      witness_find_lib "UInt8::or" (by decide),
      witness_find_lib "UInt8::xor" (by decide),
      witness_find_lib "UInt8::xor_split4" (by decide),
      witness_find_lib "UInt8::xor_split7" (by decide),
      witness_find_lib "UInt8::join4" (by decide),
      witness_find_lib "UInt8::join7" (by decide),
      witness_find_lib "UInt32::from_bytes" (by decide),
      witness_find_lib "UInt32::to_bytes" (by decide),
      witness_find_lib "UInt32::compact_field" (by decide),
      witness_find_lib "UInt32::compact" (by decide),
      witness_find_lib "UInt32::from_fields" (by decide),
      witness_find_lib "UInt32::from_field" (by decide),
      witness_find_lib "UInt32::add" (by decide),
      witness_find_lib "UInt32::add3" (by decide),
      witness_find_lib "UInt32::sub_borrow" (by decide),
      witness_find_lib "UInt32::sub" (by decide),
      witness_find_lib "UInt32::compact_less_than" (by decide),
      witness_find_lib "UInt32::less_than" (by decide),
      witness_find_lib "UInt32::xor" (by decide),
      witness_find_lib "UInt32::and" (by decide),
      witness_find_lib "UInt32::or" (by decide),
      witness_find_lib "UInt32::rotr8" (by decide),
      witness_find_lib "UInt32::rotr16" (by decide),
      witness_find_lib "UInt32::xor_rotr7" (by decide),
      witness_find_lib "UInt32::xor_rotr12" (by decide)]
  exact hu

private theorem witnessSourceGoldilocks_u32LibTyped_ok :
    checkU32LibTyped witnessSourceGoldilocks = true := by
  have href := u32SpecWitnessSource_check fieldCompatible64_goldilocks
  simp only [checkU32WorldSpec, Bool.and_eq_true] at href
  have hlt := href.1.2
  unfold checkU32LibTyped checkFnTyped at hlt ⊢
  rw [witness_find_lib "UInt8::to_field" (by decide),
      witness_find_lib "UInt8::from_fields" (by decide),
      witness_find_lib "UInt8::raw_or" (by decide),
      witness_find_lib "UInt8::or" (by decide),
      witness_find_lib "UInt8::xor" (by decide),
      witness_find_lib "UInt32::to_bytes" (by decide),
      witness_find_lib "UInt32::compact_field" (by decide),
      witness_find_lib "UInt32::compact" (by decide),
      witness_find_lib "UInt32::from_fields" (by decide),
      witness_find_lib "UInt32::from_field" (by decide),
      witness_find_lib "UInt32::add" (by decide),
      witness_find_lib "UInt32::sub_borrow" (by decide),
      witness_find_lib "UInt32::sub" (by decide),
      witness_find_lib "UInt32::xor" (by decide),
      witness_find_lib "UInt32::or" (by decide),
      witness_find_lib "UInt32::expand" (by decide),
      witness_find_lib "UInt32::compact_from_field" (by decide)]
  exact hlt

private theorem witnessSourceGoldilocks_checkTypedTier :
    checkTypedTier witnessSourceGoldilocks witnessLpOrig.tier = true := by
  simp [checkTypedTier, witnessLpOrig, witnessSourceGoldilocks_tables_ok,
    witnessSourceGoldilocks_u32Fns_ok]

private theorem witness_checkFunction_prog {f : Fn}
    (hf : (witnessPrunedFns.map (mkWitnessProgFn' U32.Goldilocks.F)).find?
      (fun g => g.name == qualified f.name) = some (mkWitnessProgFn' U32.Goldilocks.F f)) :
    World.checkFunction witnessSourceGoldilocks f = true := by
  have hnotL : qualified f.name ∉
      (((u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32 ++
        [witnessIxVMReadTagFn U32.Goldilocks.F, witnessVerifyClaimFn U32.Goldilocks.F]).map (·.name)) := by
    simp only [List.map_append, witness_u32LibNames, List.map_cons, List.map_nil]
    intro hmem
    have hprog : isProgQName (qualified f.name) = true := isProgQName_qualified f.name
    have hall : ∀ nm ∈ (["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field"] ++ ["IxVMIO::read_tag", "IxVM::verify_claim"]),
       isProgQName nm = false := by decide +kernel
    rw [hall _ hmem] at hprog; cases hprog
  have hfind : witnessSourceGoldilocks.program.findFunction? (qualified f.name) =
      some (mkWitnessProgFn' U32.Goldilocks.F f) := by
    unfold Generic.Program.findFunction?
    change (((u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32 ++
      [witnessIxVMReadTagFn U32.Goldilocks.F, witnessVerifyClaimFn U32.Goldilocks.F]) ++
      witnessPrunedFns.map (mkWitnessProgFn' U32.Goldilocks.F)).find? _ = _
    rw [findFunction?_append_right _ _ _ hnotL, hf]
  unfold World.checkFunction
  rw [hfind]
  simp [mkWitnessProgFn']

private theorem witness_checkPrunedFunctions :
    checkPrunedFunctions witnessSourceGoldilocks witnessRoots witnessOrigFns = true := by
  unfold checkPrunedFunctions
  rw [witness_pruned_eq]
  simp only [witnessPrunedFns, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · exact witness_checkFunction_prog (by simp [witnessPrunedFns, mkWitnessProgFn', witnessParamsEntryFn, qualified])
  · exact witness_checkFunction_prog (by simp [witnessPrunedFns, mkWitnessProgFn', witnessParamsEntryFn, witnessOptF0, witnessFusedRootFn, qualified])
  · exact witness_checkFunction_prog (by simp [witnessPrunedFns, mkWitnessProgFn', witnessParamsEntryFn, witnessOptF0, witnessFusedRootFn, u32OfFieldFn, qualified])

private theorem witness_checkOnlyPruned :
    checkOnlyPruned witnessSourceGoldilocks witnessRoots witnessOrigFns = true := by
  unfold checkOnlyPruned
  dsimp only
  rw [witness_pruned_eq, witness_opt_eq]
  have hnf : World.checkNoFunction witnessSourceGoldilocks (qualified witnessOptF1.name) = true :=
    checkNoFunction_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [witnessSourceGoldilocks_fnNames]; decide))
  have hmap : (witnessSourceGoldilocks.tables.findMap? (qualified witnessOptF1.name)).isNone = true := by
    decide +kernel
  simp only [witnessOptFns, witnessPrunedFns, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, hnf, hmap]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp, by decide +kernel⟩

private theorem filter_congr_fn {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, h hd List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem all_congr_fn {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, h hd List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem witness_checkHelpersCoreAug :
    checkHelpersSelfContained (coreFnsAug witnessOrigFns) = true := by
  rw [witness_coreAug_eq]
  unfold checkHelpersSelfContained
  have hF0 : isFixedHelperB witnessFusedRootFn = false := by
    unfold isFixedHelperB; decide +kernel
  have hFix : ∀ f ∈ [witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers,
      isFixedHelperB f = noInlinableCalls f.body := by
    intro f hf
    apply isFixedHelperB_eq_of_isSimpFixed
    have hall : (([witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers).all
        fun g => isSimpFixed false g.body) = true := by decide +kernel
    exact List.all_eq_true.mp hall f hf
  dsimp only [witnessCore3]
  rw [List.cons_append, List.filter_cons, hF0, filter_congr_fn hFix, List.all_cons, hF0]
  have hallEq : (([witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers).all fun f =>
      !isFixedHelperB f || exprCallsBool
        (fun nm => !isProgQName nm ||
          ((List.filter (fun f => noInlinableCalls f.body)
            ([witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers)).map fun f => qualified f.name).contains nm)
        (qualifyExpr f.body)) =
      (([witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers).all fun f =>
      !noInlinableCalls f.body || exprCallsBool
        (fun nm => !isProgQName nm ||
          ((List.filter (fun f => noInlinableCalls f.body)
            ([witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers)).map fun f => qualified f.name).contains nm)
        (qualifyExpr f.body)) :=
    all_congr_fn fun f hf => by rw [hFix f hf]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.true_and]
  rw [hallEq]
  decide +kernel

private theorem witness_checkEmittedHelpers :
    checkEmittedHelpersSelfContained witnessSourceGoldilocks witnessOrigFns = true := by
  unfold checkEmittedHelpersSelfContained
  have hP : isFixedHelperCheck witnessParamsEntryFn = false := by
    unfold isFixedHelperCheck; decide +kernel
  have hF0 : isFixedHelperCheck witnessFusedRootFn = false := by
    unfold isFixedHelperCheck; decide +kernel
  have hF1 : isFixedHelperCheck witnessInlineAddFn = noInlinableCalls witnessInlineAddFn.body :=
    isFixedHelperCheck_eq_of_isSimpFixed (by decide +kernel)
  have hU32 : isFixedHelperCheck u32OfFieldFn = noInlinableCalls u32OfFieldFn.body :=
    isFixedHelperCheck_eq_of_isSimpFixed (by decide +kernel)
  dsimp only
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    intro h hh
    change h ∈ ["u32_of_field", "u32_shr", "u32_shl", "u32_mul"] at hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · have hf : witnessOrigFns.find? (fun f => f.name == "u32_of_field") = some u32OfFieldFn := rfl
      rw [hf]
      dsimp only
      rw [hU32]
      decide +kernel
    · rfl
    · rfl
    · rfl
  · simp only [witnessOrigFns, List.filter_cons, List.filter_nil, List.all_cons, List.all_nil,
      hP, hF0, hF1, hU32]
    decide +kernel

private theorem witness_checkHelpersOrigFalse :
    checkHelpersSelfContained witnessOrigFns = false := by
  unfold checkHelpersSelfContained
  have hP : isFixedHelperB witnessParamsEntryFn = false := by
    unfold isFixedHelperB; decide +kernel
  have hF0 : isFixedHelperB witnessFusedRootFn = false := by
    unfold isFixedHelperB; decide +kernel
  have hF1 : isFixedHelperB witnessInlineAddFn = noInlinableCalls witnessInlineAddFn.body :=
    isFixedHelperB_eq_of_isSimpFixed (by decide +kernel)
  have hU32 : isFixedHelperB u32OfFieldFn = noInlinableCalls u32OfFieldFn.body :=
    isFixedHelperB_eq_of_isSimpFixed (by decide +kernel)
  simp only [witnessOrigFns, List.filter_cons, List.filter_nil, hP, hF0, hF1, hU32]
  decide +kernel

private theorem witness_checkCoreOptAgrees :
    checkCoreOptAgrees witnessOrigFns (coreFns witnessOrigFns) (coreFnsAug witnessOrigFns) = true := by
  obtain ⟨tail, htail, htailNames⟩ := witness_coreAug_opt_prefix
  unfold checkCoreOptAgrees
  dsimp only
  rw [witness_opt_eq, htail, witness_core_eq]
  have hfind0 : ([witnessOptF0, witnessOptF1, u32OfFieldFn] ++ tail).find?
      (fun g => g.name == witnessFusedRootFn.name) = some witnessOptF0 := by
    simp [witnessOptF0, witnessFusedRootFn]
  have hfind1 : ([witnessOptF0, witnessOptF1, u32OfFieldFn] ++ tail).find?
      (fun g => g.name == witnessInlineAddFn.name) = some witnessOptF1 := by
    simp [witnessOptF0, witnessOptF1, witnessFusedRootFn, witnessInlineAddFn]
  have hfind2 : ([witnessOptF0, witnessOptF1, u32OfFieldFn] ++ tail).find?
      (fun g => g.name == u32OfFieldFn.name) = some u32OfFieldFn := by
    simp [witnessOptF0, witnessOptF1, witnessFusedRootFn, witnessInlineAddFn, u32OfFieldFn]
  have hnodup : decide (([witnessOptF0, witnessOptF1, u32OfFieldFn] ++ tail).map (·.name)).Nodup = true := by
    rw [List.map_append, htailNames]
    decide +kernel
  simp only [witnessCore3, List.all_cons, List.all_nil, Bool.and_true, hfind0, hfind1, hfind2, hnodup]
  decide +kernel

private theorem witness_checkVerbatimClosedOk :
    checkVerbatimClosedOk witnessOrigFns = true := by
  unfold checkVerbatimClosedOk verbatimClosedFns isVerbatimUnderOptimizePre
  rw [witness_bim_eq, witness_opt_eq]
  decide +kernel

private theorem witness_checkCoreClosed :
    checkCoreClosed witnessOrigFns (coreFns witnessOrigFns) = true := by
  rw [witness_core_eq]
  unfold checkCoreClosed
  dsimp only
  rw [witness_opt_eq]
  decide +kernel

private theorem witness_checkPassAll :
    (let enums := witnessLpOrig.program.enums
     let fns := witnessLpOrig.program.functions
     let extraSigs := fnSigsOfSource witnessSourceGoldilocks
     let extraTrivial := extraSigs.filter fun e => !witnessSkip.contains e.1 && isValOkTrivial enums e.2.2
     let fnsCore := coreFns fns
     let coreNames := fnsCore.map (·.name)
     let vcNames := (verbatimClosedFns fns).map (·.name)
     fns.all fun f =>
       coreNames.contains f.name ||
       (isVerbatimUnderOptimize fns f &&
         (tcCheck (fnSigsOfWith extraTrivial fns) enums f.params f.body f.result ||
          (vcNames.contains f.name && isValOkTrivial enums f.result)))) = true := by
  dsimp only [witnessLpOrig]
  rw [witness_core_eq]
  unfold verbatimClosedFns isVerbatimUnderOptimize isVerbatimUnderOptimizePre
  rw [witness_bim_eq, witness_opt_eq]
  decide +kernel

private theorem witnessSourceGoldilocks_checkDriver :
    checkInlineFuseDriverExceptDynamic witnessSkip witnessSourceGoldilocks
      witnessRoots witnessLpOrig = true := by
  unfold checkInlineFuseDriverExceptDynamic
  have htier := witnessSourceGoldilocks_checkTypedTier
  dsimp only [witnessLpOrig] at htier ⊢
  rw [htier,
      witness_checkPrunedFunctions,
      witness_checkOnlyPruned,
      witness_checkEmittedHelpers,
      witness_checkHelpersCoreAug,
      witness_checkCoreClosed,
      witness_checkCoreOptAgrees,
      witness_checkVerbatimClosedOk]
  have hpass := witness_checkPassAll
  dsimp only [witnessLpOrig, isVerbatimUnderOptimize] at hpass
  rw [hpass]
  have h1 : (witnessSkip.all fun nm => !isProgQName nm) = true := by decide +kernel
  have h2 : checkInlineFuseSideCondExceptDynamic witnessSkip (fnSigsOfSource witnessSourceGoldilocks)
      [] witnessOrigFns = true := by decide +kernel
  have h3 : checkNoDollarCalls witnessSourceGoldilocks = true := by decide +kernel
  have h4 : checkNoCallsTo witnessSkip witnessSourceGoldilocks = true := by decide +kernel
  have h5 : checkProgNonGeneric witnessSourceGoldilocks = true := by decide +kernel
  have h6 : checkNoDollarMaps witnessSourceGoldilocks = true := by decide +kernel
  have h7 : checkLibNoProgCallsExcept witnessSkip witnessSourceGoldilocks = true := by decide +kernel
  have h8 : checkInlineFuseSideCondExt
      ((fnSigsOfSource witnessSourceGoldilocks).filter fun e =>
        !witnessSkip.contains e.1 && isValOkTrivial [] e.2.2)
      [] (coreFnsAug witnessOrigFns) = true := by
    rw [witness_coreAug_eq]; decide +kernel
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, Bool.and_true]

private theorem witnessSourceGoldilocks_specCore :
    U32WorldSpecBounded
      (unfusedWorldExcept witnessSkip witnessSourceGoldilocks.world
        (coreFnsAug witnessLpOrig.program.functions)) u32SpecDepth := by
  refine u32WorldSpecBounded_unfusedWorldExcept_of_check fieldCompatible64_goldilocks
    (by decide +kernel)
    witnessSourceGoldilocks_checkTypedTier
    witnessSourceGoldilocks_extraTables_ok
    witnessSourceGoldilocks_u32LibTyped_ok
    (by decide +kernel)
    (by dsimp only [witnessLpOrig]; rw [witness_coreAug_eq]; decide +kernel)
    (by dsimp only [witnessLpOrig]; rw [witness_coreAug_eq]; decide +kernel)

/-- **Compile-Time Goldilocks Non-Vacuity Witness (`S5-04`):**
constructs a REAL `Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F` containing BOTH
an `IxVMIO::read_tag` reader (called by a `ParamsEntry`-style entrypoint), an outer
skipped wrapper `"IxVM::verify_claim"`, and a fused `Prog::` function using only
`u32_of_field` (without unused `u32_shr`/`u32_shl`/`u32_mul`), proving:
1. `checkInlineFuseDriverExceptDynamic skip sPruned roots lpOrig = true`
2. `checkEmittedHelpersSelfContained sPruned lpOrig.program.functions = true`
3. Constructive `U32WorldSpecBounded` on `unfusedWorldExcept skip sPruned.world (coreFnsAug fns)`
4. Negative controls: the old static checks (`checkInlineFuseSideCond`,
   `checkHelpersSelfContained`, `checkInlineFuseDriverExcept`) ALL return `false` on this
   exact program! -/
theorem inlineFuseDriver_nonvacuous_with_ixvmio :
    ∃ (skip : List String) (sPruned : Generic.Source U32.Goldilocks.F)
      (roots : List String) (lpOrig : LoweredProgram),
      checkInlineFuseDriverExceptDynamic skip sPruned roots lpOrig = true ∧
      checkEmittedHelpersSelfContained sPruned lpOrig.program.functions = true ∧
      U32WorldSpecBounded
        (unfusedWorldExcept skip sPruned.world (coreFnsAug lpOrig.program.functions))
        u32SpecDepth ∧
      checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions = false ∧
      checkHelpersSelfContained lpOrig.program.functions = false ∧
      checkInlineFuseDriverExcept skip sPruned roots lpOrig = false :=
  ⟨witnessSkip, witnessSourceGoldilocks, witnessRoots, witnessLpOrig,
   witnessSourceGoldilocks_checkDriver,
   witness_checkEmittedHelpers,
   witnessSourceGoldilocks_specCore,
   by decide +kernel,
   witness_checkHelpersOrigFalse,
   by
     unfold checkInlineFuseDriverExcept
     have h : checkInlineFuseSideCond witnessLpOrig.program.enums witnessLpOrig.program.functions = false := by
       decide +kernel
     simp [h]⟩

/-- Direct compile-time instantiation of `inlineFuse_driver_except_dynamic_entry_backward_N`
on the concrete Goldilocks `IxVMIO::read_tag` + fused `UInt32::add3` witness (`S5-04`). -/
example {d : Nat} {args : List (SourceValue U32.Goldilocks.F)}
    {h h' : Heap U32.Goldilocks.F} {r : SourceValue U32.Goldilocks.F}
    (hlen : args.length = witnessParamsEntryFn.params.length)
    (ev : EvalFnN witnessSourceGoldilocks.world d (qualified witnessParamsEntryFn.name) args h r h') :
    EvalFnN (unfusedWorldExcept witnessSkip witnessSourceGoldilocks.world
      witnessLpOrig.program.functions)
      (inlineFuseDepthBound u32SpecDepth d) (qualified witnessParamsEntryFn.name) args h r h' :=
  inlineFuse_driver_except_dynamic_entry_backward_N
    witnessSourceGoldilocks_checkDriver
    witnessSourceGoldilocks_specCore
    (by simp [witnessLpOrig, witnessOrigFns])
    (by intro p hp; simp [witnessParamsEntryFn] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide +kernel)
    hlen ev

end NonVacuityWitness

/-! ## Section 5: Axiom Fences -/

/--
info: 'IxCC.AiurBackend.InlineFuseNonVac.inlineFuse_driver_except_dynamic_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_except_dynamic_backward

/--
info: 'IxCC.AiurBackend.InlineFuseNonVac.inlineFuse_driver_except_dynamic_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_except_dynamic_backward_N

/--
info: 'IxCC.AiurBackend.InlineFuseNonVac.inlineFuse_driver_except_dynamic_entry_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_except_dynamic_entry_backward_N

/--
info: 'IxCC.AiurBackend.InlineFuseNonVac.inlineFuseDriver_nonvacuous_with_ixvmio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuseDriver_nonvacuous_with_ixvmio

end IxCC.AiurBackend.InlineFuseNonVac
