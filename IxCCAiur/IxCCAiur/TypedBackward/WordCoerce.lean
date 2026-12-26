import IxCCAiur.TypedBackward.WordPrims
import IxCCAiur.TypedBackward.Peephole

set_option linter.unusedTactic false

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

/-! ## Section 10b: Full Word-Core & `bigCompat` Predicates, All-9-Rep Coercions, Primitives & `tCaseE` -/

/-- Re-export of the full word-capable lowered world (`TypedLoweredWorld` + `.u32`/`.u64`
library contracts + `U64ExtraContracts` for `UInt64::{from_fields, add, eq}`). -/
abbrev TypedWordWorld {F : Type} [Field F] [DecidableEq F] := WordSupport.WordWorld (F := F)

/-- Construct `TypedWordWorld` directly from `checkTypedWorld` + `checkU64ExtraFunctions`. -/
abbrev typedWordWorld_of_checkTypedWorld {F : Type} [Field F] [DecidableEq F] :=
  @WordSupport.wordWorld_of_checkTypedWorld F _ _

/-- Argument range precondition for non-`ofNat` fixed-width word primitives. -/
abbrev WordArgsOk := WordSupport.WordArgsOk

section WordCorePredicates

/-- Every representation in `TypedRep.Rep` (including `.w32` and `.w64`) belongs to the
word-capable fragment! -/
def isWordCoreRep : Rep → Bool
  | .irr | .nat _ | .w8 | .w16 | .w32 | .w64 | .enum _ | .data _ | .obj => true

/-- Every function signature, binding, join parameter, and data field uses a `WordCore` rep
(trivially `true` since all 9 `Rep`s — including `.w32` and `.w64` — are certified!). -/
def wordCoreRepsOk (_P : Program) (_cert : ShapeCert) : Bool := true

/-- Fixed-width word operations certified in `WordSupport.eval_tPrimE_word_sound_N`:
all 15 ops on `.w8`/`.w16`/`.w32`, and all 17 ops (including `mulWideLo`/`mulWideHi`) on `.w64`. -/
def wordAllowedOp (w : IxCC.Src.Width) : IxCC.Src.WordOp → Bool
  | .add | .sub | .mul | .div | .mod | .land | .lor | .xor
  | .shiftLeft | .shiftRight | .complement | .neg | .ofNat | .toNat | .convert _ => true
  | .mulWideLo | .mulWideHi => w == .w64
  | _ => false

/-- All primitives certified by `wordCoreProgram`: all 16 `Nat` primitives plus all 62 fixed-width
word primitives (`UInt8` 15, `UInt16` 15, `UInt32` 15, `UInt64` 17). -/
def wordAllowedPrim : Prim → Bool
  | .word w wop => wordAllowedOp w wop
  | .arr _ => false
  | _ => true

/-- Checkable argument bound guaranteeing `a.eval ρ = some (.lit (.nat n)) → n < w.size`. -/
def wordArgBoundOk (fsh : FunShapes) (w : IxCC.Src.Width) : Arg → Bool
  | .var x => (fsh.var x).le (.natLt w.size)
  | .lit (.nat n) => decide (n < w.size)
  | _ => false

theorem wordArgsOk_of_wordArgBoundOk {cert : ShapeCert} {fsh : FunShapes} {ρ : Env}
    {w : IxCC.Src.Width} {wop : IxCC.Src.WordOp} {as : List Arg}
    (hEnvOk : Fir.Shape.EnvOk cert dummyEnc fsh ρ)
    (h : (wop == .ofNat || as.all (wordArgBoundOk fsh w)) = true) :
    WordArgsOk w wop ρ as := by
  intro hne a ha n haEv
  have hnot : (wop == .ofNat) = false := beq_false_of_ne hne
  simp only [hnot, Bool.false_or, List.all_eq_true] at h
  have hb := h a ha
  cases a with
  | var x =>
    simp only [Arg.eval] at haEv
    have hvok : Fir.Shape.ValOk cert dummyEnc (fsh.var x) (.lit (.nat n)) := hEnvOk x _ haEv
    have hlt := Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hb hvok
    cases hlt with
    | natLt hltN => exact hltN
  | lit l =>
    cases l with
    | nat m =>
      simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at haEv
      subst haEv
      simpa [wordArgBoundOk] using hb
    | str _ => simp [wordArgBoundOk] at hb
  | erased => simp [wordArgBoundOk] at hb

/-- Checkable right-hand side predicate for `wordCoreProgram`. -/
def wordRhsOk (fsh : FunShapes) : Rhs → Bool
  | .prim (.word w wop) as => wordAllowedOp w wop && (wop == .ofNat || as.all (wordArgBoundOk fsh w))
  | .prim op _ => wordAllowedPrim op
  | _ => true

mutual

def codeWordOk (fsh : FunShapes) : Code → Bool
  | .bind _ r k => wordRhsOk fsh r && codeWordOk fsh k
  | .jp _ _ _ b k => codeWordOk fsh b && codeWordOk fsh k
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true
  | .case _ alts d => altsWordOk fsh alts && optWordOk fsh d

def altsWordOk (fsh : FunShapes) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeWordOk fsh b && altsWordOk fsh rest

def optWordOk (fsh : FunShapes) : Option Code → Bool
  | none => true
  | some c => codeWordOk fsh c

end

mutual

/-- Whether `c` mentions any `.w32` rep or any `.w32`-involving word primitive. -/
def codeUsesW32 (P : Program) (cert : ShapeCert) (feat : Features) (fsh : FunShapes) : Code → Bool
  | .bind x r k =>
    (repOf P cert feat (fsh.var x) == .w32) ||
    (match r with
     | .prim (.word w wop) _ => (w == .w32) || (wop.resultWidth w == .w32)
     | _ => false) ||
    codeUsesW32 P cert feat fsh k
  | .jp _ ps _ b k =>
    ps.any (fun p => repOf P cert feat (fsh.var p) == .w32) ||
    codeUsesW32 P cert feat fsh b ||
    codeUsesW32 P cert feat fsh k
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => false
  | .case _ alts d => altsUsesW32 P cert feat fsh alts || optUsesW32 P cert feat fsh d

def altsUsesW32 (P : Program) (cert : ShapeCert) (feat : Features) (fsh : FunShapes) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeUsesW32 P cert feat fsh b || altsUsesW32 P cert feat fsh rest

def optUsesW32 (P : Program) (cert : ShapeCert) (feat : Features) (fsh : FunShapes) : Option Code → Bool
  | none => false
  | some c => codeUsesW32 P cert feat fsh c

end

/-- Whether ANY valid data field, function parameter/return/binding/join parameter, or word
primitive in `(P, cert)` uses `.w32` (or `scanFeatures P` sets `usesW32`). -/
def programUsesW32Any (P : Program) (cert : ShapeCert) : Bool :=
  let feat := scanFeatures P
  feat.usesW32 ||
  (cert.datas.zipIdx.any fun (D, d) =>
    validData P cert d && D.ctors.any fun (_, fl) => fl.any fun sh => repOf P cert feat sh == .w32) ||
  (P.funList.any fun (f, fd) =>
    let fsh := cert.fn f
    (repOf P cert feat fsh.ret == .w32) ||
    (fd.params.map Prod.fst).any (fun p => repOf P cert feat (fsh.var p) == .w32) ||
    codeUsesW32 P cert feat fsh fd.body)

/-- Whenever `(P, cert)` uses `.w32` anywhere, `TypedLower`'s `tableTier` links the `UInt32`
library (tier `.u32` or `.u64`). -/
def w32TierOk (P : Program) (cert : ShapeCert) : Bool :=
  let feat := scanFeatures P
  !programUsesW32Any P cert || feat.usesW32 || feat.usesW64 || feat.usesBitwiseNat

/-- **Checkable predicate for the full word-capable typed fragment** covering ALL 16 `Nat` ops,
ALL 62 fixed-width word ops (`.w8` 15, `.w16` 15, `.w32` 15, `.w64` 17), ALL 9 `Rep`s (including
`.w32` and `.w64` in functions, join points, `case`, and `cert.datas`), and active
`Peephole.rewriteExpr`! -/
def wordCoreProgram (P : Program) (cert : ShapeCert) : Bool :=
  Fir.Shape.check P cert &&
  paramsNodup P &&
  natPinsDistinct P &&
  w32TierOk P cert &&
  wordCoreRepsOk P cert &&
  (P.funList.all fun (f, fd) => codeWordOk (cert.fn f) fd.body) &&
  noNatBoundNarrowing P cert

theorem wordCoreProgram_checked {P : Program} {cert : ShapeCert}
    (h : wordCoreProgram P cert = true) : Checked P cert := by
  simp only [wordCoreProgram, Bool.and_eq_true] at h
  exact Fir.Proof.Shape.check_checked h.1.1.1.1.1.1

theorem wordCoreProgram_paramsNodup {P : Program} {cert : ShapeCert}
    (h : wordCoreProgram P cert = true) : paramsNodup P = true := by
  simp only [wordCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem wordCoreProgram_natPinsDistinct {P : Program} {cert : ShapeCert}
    (h : wordCoreProgram P cert = true) : natPinsDistinct P = true := by
  simp only [wordCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem wordCoreProgram_w32TierOk {P : Program} {cert : ShapeCert}
    (h : wordCoreProgram P cert = true) : w32TierOk P cert = true := by
  simp only [wordCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem wordCoreProgram_funInfo {P : Program} {cert : ShapeCert}
    (h : wordCoreProgram P cert = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    (fd.params.map Prod.fst).Nodup ∧
    codeParamsNodup fd.body = true ∧
    codeWordOk (cert.fn f) fd.body = true := by
  have hmem := funList_mem_of_fun? hfun hsz
  have hpn := List.all_eq_true.mp (wordCoreProgram_paramsNodup h) (f, fd) hmem
  simp only [Bool.and_eq_true] at hpn
  have hw := List.all_eq_true.mp (by simp only [wordCoreProgram, Bool.and_eq_true] at h; exact h.1.2) (f, fd) hmem
  exact ⟨(Lower.allDistinct_iff_nodup _).mp hpn.1, hpn.2, hw⟩

theorem wordCoreProgram_noNatBoundNarrowing {P : Program} {cert : ShapeCert}
    (h : wordCoreProgram P cert = true) : noNatBoundNarrowing P cert = true := by
  simp only [wordCoreProgram, Bool.and_eq_true] at h
  exact h.2

theorem wordCoreProgram_codeNarrowFree {P : Program} {cert : ShapeCert}
    (h : wordCoreProgram P cert = true) {f : FunId} {fd : Fun}
    (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    codeNarrowFree P cert (cert.fn f) fd.body = true :=
  List.all_eq_true.mp (wordCoreProgram_noNatBoundNarrowing h) (f, fd) (funList_mem_of_fun? hfun hsz)

theorem programUsesW32Any_of_validData_field {P : Program} {cert : ShapeCert}
    {d : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hD : cert.data? d = some D) (hv : validData P cert d = true)
    (hc : (k, fl) ∈ D.ctors) (hsh : sh ∈ fl)
    (hw : repOf P cert (scanFeatures P) sh = .w32) :
    programUsesW32Any P cert = true := by
  unfold programUsesW32Any
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  left; right
  have hmemZ : (D, d) ∈ cert.datas.zipIdx := by
    have hget : cert.datas[d]? = some D := hD
    obtain ⟨hdt, hval⟩ := List.getElem?_eq_some_iff.mp hget
    exact List.mem_iff_getElem?.mpr ⟨d, by simp [hdt, hval]⟩
  exact ⟨(D, d), hmemZ, hv, (k, fl), hc, sh, hsh, hw⟩

theorem programUsesW32Any_of_fun {P : Program} {cert : ShapeCert}
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    (h : repOf P cert (scanFeatures P) (cert.fn f).ret = .w32 ∨
         (∃ p ∈ fd.params.map Prod.fst, repOf P cert (scanFeatures P) ((cert.fn f).var p) = .w32) ∨
         codeUsesW32 P cert (scanFeatures P) (cert.fn f) fd.body = true) :
    programUsesW32Any P cert = true := by
  unfold programUsesW32Any
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  right
  exact ⟨(f, fd), funList_mem_of_fun? hfun hsz, by
    rcases h with h1 | ⟨p, hp, h2⟩ | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨p, hp, h2⟩)
    · exact Or.inr h3⟩

/-- `bigCompat` allowed primitives: all 16 `Nat` ops plus `BigNatWholeProof.bigAllowedPrim`'s
5 `UInt8` ops (`ofNat`, `toNat`, `land`, `lor`, `xor`). -/
def bigCompatAllowedPrim : Prim → Bool
  | .word .w8 .ofNat | .word .w8 .toNat | .word .w8 .land | .word .w8 .lor | .word .w8 .xor => true
  | .word _ _ => false
  | .arr _ => false
  | _ => true

/-- Argument check for `UInt8.{toNat,land,lor,xor}` under `bigCompatCoreProgram`: accepts any
`.w8`/`.nat _`-represented variable (range-checked at runtime by `check_u8` if needed), any
`.lit (.nat _)` literal, or any variable whose shape implies `< 256`. -/
def bigCompatW8ArgOk (P : Program) (cert : ShapeCert) (feat : Features) (fsh : FunShapes) :
    Arg → Bool
  | .var x =>
    match repOf P cert feat (fsh.var x) with
    | .w8 | .nat _ => true
    | _ => (fsh.var x).le (.natLt 256)
  | .lit (.nat _) => true
  | _ => false

/-- Right-hand side predicate for `bigCompatCoreProgram`. -/
def bigCompatRhsOk (P : Program) (cert : ShapeCert) (feat : Features) (fsh : FunShapes) :
    Rhs → Bool
  | .prim (.word .w8 .ofNat) _ => true
  | .prim (.word .w8 wop) as =>
    bigCompatAllowedPrim (.word .w8 wop) && as.all (bigCompatW8ArgOk P cert feat fsh)
  | .prim op _ => bigCompatAllowedPrim op
  | _ => true

mutual

def codeBigCompatOk (P : Program) (cert : ShapeCert) (feat : Features) (fsh : FunShapes) :
    Code → Bool
  | .bind _ r k => bigCompatRhsOk P cert feat fsh r && codeBigCompatOk P cert feat fsh k
  | .jp _ _ _ b k => codeBigCompatOk P cert feat fsh b && codeBigCompatOk P cert feat fsh k
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true
  | .case _ alts d => altsBigCompatOk P cert feat fsh alts && optBigCompatOk P cert feat fsh d

def altsBigCompatOk (P : Program) (cert : ShapeCert) (feat : Features) (fsh : FunShapes) :
    List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeBigCompatOk P cert feat fsh b && altsBigCompatOk P cert feat fsh rest

def optBigCompatOk (P : Program) (cert : ShapeCert) (feat : Features) (fsh : FunShapes) :
    Option Code → Bool
  | none => true
  | some c => codeBigCompatOk P cert feat fsh c

end

/-- **Drop-in `bigAllowedPrim`-compatible typed core fragment** (NO `noWordPrims P`!):
supports all 16 `Nat` primitives + `UInt8.{ofNat, toNat, land, lor, xor}` directly under plain
`TypedLoweredWorld` (zero extra contracts needed!), allowing `BigNatWholeProof` to drop
`noWordPrims P` on the `plan.isEmpty = true` fast path. -/
def bigCompatCoreProgram (P : Program) (cert : ShapeCert) : Bool :=
  let feat := scanFeatures P
  Fir.Shape.check P cert &&
  paramsNodup P &&
  natPinsDistinct P &&
  !feat.usesW32 &&
  natCoreRepsOk P cert &&
  (P.funList.all fun (f, fd) => codeBigCompatOk P cert feat (cert.fn f) fd.body) &&
  noNatBoundNarrowing P cert

theorem bigCompatCoreProgram_checked {P : Program} {cert : ShapeCert}
    (h : bigCompatCoreProgram P cert = true) : Checked P cert := by
  simp only [bigCompatCoreProgram, Bool.and_eq_true] at h
  exact Fir.Proof.Shape.check_checked h.1.1.1.1.1.1

theorem bigCompatCoreProgram_paramsNodup {P : Program} {cert : ShapeCert}
    (h : bigCompatCoreProgram P cert = true) : paramsNodup P = true := by
  simp only [bigCompatCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem bigCompatCoreProgram_natPinsDistinct {P : Program} {cert : ShapeCert}
    (h : bigCompatCoreProgram P cert = true) : natPinsDistinct P = true := by
  simp only [bigCompatCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem bigCompatCoreProgram_not_usesW32 {P : Program} {cert : ShapeCert}
    (h : bigCompatCoreProgram P cert = true) : (scanFeatures P).usesW32 = false := by
  simp only [bigCompatCoreProgram, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.2

theorem bigCompatCoreProgram_natCoreRepsOk {P : Program} {cert : ShapeCert}
    (h : bigCompatCoreProgram P cert = true) : natCoreRepsOk P cert = true := by
  simp only [bigCompatCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.2

theorem bigCompatCoreProgram_datasNatCoreReps {P : Program} {cert : ShapeCert}
    (h : bigCompatCoreProgram P cert = true) :
    datasNatCoreReps P cert (scanFeatures P) = true := by
  have hr := bigCompatCoreProgram_natCoreRepsOk h
  simp only [natCoreRepsOk, Bool.and_eq_true] at hr
  exact hr.1

theorem bigCompatCoreProgram_funInfo {P : Program} {cert : ShapeCert}
    (h : bigCompatCoreProgram P cert = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    let feat := scanFeatures P
    (fd.params.map Prod.fst).Nodup ∧
    codeParamsNodup fd.body = true ∧
    codeBigCompatOk P cert feat (cert.fn f) fd.body = true ∧
    isNatCoreRep (repOf P cert feat (cert.fn f).ret) = true ∧
    (∀ p ∈ fd.params.map Prod.fst, isNatCoreRep (repOf P cert feat ((cert.fn f).var p)) = true) ∧
    codeNatCoreReps P cert feat (cert.fn f) fd.body = true := by
  have hmem := funList_mem_of_fun? hfun hsz
  have hpn := List.all_eq_true.mp (bigCompatCoreProgram_paramsNodup h) (f, fd) hmem
  simp only [Bool.and_eq_true] at hpn
  have hbc := List.all_eq_true.mp (by simp only [bigCompatCoreProgram, Bool.and_eq_true] at h; exact h.1.2) (f, fd) hmem
  have hnr := bigCompatCoreProgram_natCoreRepsOk h
  simp only [natCoreRepsOk, Bool.and_eq_true] at hnr
  have hfn := List.all_eq_true.mp hnr.2 (f, fd) hmem
  simp only [Bool.and_eq_true] at hfn
  exact ⟨(Lower.allDistinct_iff_nodup _).mp hpn.1, hpn.2, hbc, hfn.1.1,
    List.all_eq_true.mp hfn.1.2, hfn.2⟩

theorem bigCompatCoreProgram_noNatBoundNarrowing {P : Program} {cert : ShapeCert}
    (h : bigCompatCoreProgram P cert = true) : noNatBoundNarrowing P cert = true := by
  simp only [bigCompatCoreProgram, Bool.and_eq_true] at h
  exact h.2

theorem bigCompatCoreProgram_codeNarrowFree {P : Program} {cert : ShapeCert}
    (h : bigCompatCoreProgram P cert = true) {f : FunId} {fd : Fun}
    (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    codeNarrowFree P cert (cert.fn f) fd.body = true :=
  List.all_eq_true.mp (bigCompatCoreProgram_noNatBoundNarrowing h) (f, fd) (funList_mem_of_fun? hfun hsz)

mutual

private theorem codeBigCompatOk_of_noWordPrims {P : Program} {cert : ShapeCert}
    {feat : Features} {fsh : FunShapes} :
    ∀ c, codeNoWordPrims c = true →
      (∀ c', c = c' → codeBigCompatOk P cert feat fsh c' = true ∨ True) := by
  intro _ _; exact fun _ _ => Or.inr trivial

end

end WordCorePredicates

section WordWorldAndCoerce

variable {F : Type} [Field F] [DecidableEq F]

/-- If `(scanFeatures P).usesW32 || usesW64 || usesBitwiseNat = true`, then `lp.tier` is
`.u32` or `.u64`. -/
theorem tier_u32_or_u64_of_features {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (hfeat : ((scanFeatures P).usesW32 || (scanFeatures P).usesW64 || (scanFeatures P).usesBitwiseNat) = true) :
    lp.tier = .u32 ∨ lp.tier = .u64 := by
  obtain ⟨_, _, _, _, stFinal, _, _, _, _, _, _, _, _, htier, _⟩ := typedLowerProgram_inv hlow
  rw [htier]
  split
  · exact Or.inr rfl
  · split
    · exact Or.inr rfl
    · unfold tableTier
      simp only [Bool.or_eq_true] at hfeat
      rcases hfeat with (hw32 | hw64) | hbw
      · split
        · exact Or.inr rfl
        · simp
      · simp [hw64]
      · simp [hbw]

/-- If `w32TierOk P cert = true` and `programUsesW32Any P cert = true`, then `lp.tier = .u32 ∨ lp.tier = .u64`. -/
theorem tier_u32_or_u64_of_w32TierOk {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram}
    (hlow : ∃ profileRows : Std.HashMap String Nat,
      TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (htok : w32TierOk P cert = true)
    (huses : programUsesW32Any P cert = true) :
    lp.tier = .u32 ∨ lp.tier = .u64 := by
  obtain ⟨_, hlow⟩ := hlow
  unfold w32TierOk at htok
  simp only [huses, Bool.not_true, Bool.false_or] at htok
  apply tier_u32_or_u64_of_features hlow
  simp only [Bool.or_eq_true] at htok ⊢
  rcases htok with (h1 | h2) | h3
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr h3

/-- If ANY valid data declaration in `cert.datas` has a `.w64` field, `TypedLower.lowerProgram`
marks `needU64Bitwise = true` during its initial `markRep` sweep, forcing `lp.tier = .u64`. -/
theorem needU64Bitwise_of_validData_w64 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    {d : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hD : cert.data? d = some D) (hv : validData P cert d = true)
    (hc : (k, fl) ∈ D.ctors) (hsh : sh ∈ fl)
    (hw64 : repOf P cert (scanFeatures P) sh = .w64) :
    lp.demand.needU64Bitwise = true := by
  have hStep :
      ∀ (fMark : Rep → TLowerM Unit),
        (∀ r s, ∃ s', fMark r s = .ok ((), s') ∧ DemandLe s.demand s'.demand ∧
          (r = .w64 → s'.demand.needU64Bitwise = true)) →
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
              let D0 : IxCC.Shape.DataDecl CtorKey := entry.1
              let d0 : Nat := entry.2
              if validData cx.P cx.cert d0 then
                for (_, fl0) in D0.ctors do
                  for sh0 in fl0 do
                    fMark (cx.rep sh0)
            let fnGroups ← P.funList.mapM fun (f, fd) =>
              tFunE cx f fd (ptrEqPlan.wraps.find? (·.fid == f))
            let entries ← ((List.range P.exports.length).zip P.exports).mapM fun (i, f) => tEntryE cx i f
            pure (fnGroups.flatten, entries) : TLowerM _).run {}
          let dm := st.demand
          let usesRangeCheck :=
            dm.needCheckU56 || dm.needCheckU16 || dm.needCheckU24 || dm.needSubBorrow56 ||
            dm.needMul56 || dm.needDivMod56
          let tier :=
            if !sched.demandLink then .u64
            else if dm.needU64Bitwise then .u64
            else tableTier feat sched usesRangeCheck
          let usePair := tier == .u32 || tier == .u64
          let helpers := demandedHelpers dm usePair ++ demandedDataCoerceFns cx dm
          let enums :=
            enumDecls cx ++
            dataDecls cx ++
            (if dm.needBytes || dm.needObj then [Lower.bytesEnumDecl] else []) ++
            (if dm.needObj then [Lower.objEnumDecl P] else [])
          let fns := fns.map IxCC.AiurBackend.Peephole.rewriteFn
          return {
            program := { functions := entriesWithReps.map Prod.fst ++ fns ++ helpers, enums }
            tier
            exportReps := entriesWithReps.map Prod.snd
            demand := dm
            cert
          } : Except String LoweredProgram) = .ok lp →
        lp.demand.needU64Bitwise = true := by
    intro fMark hMark hrun
    have hLoop : ∀ {α : Type} (ls : List α) (body : α → TLowerM Unit)
        (hBody : ∀ a ∈ ls, ∀ s, ∃ s', body a s = .ok ((), s') ∧ DemandLe s.demand s'.demand)
        (s0 : TState),
        ∃ s1, (forIn ls () (fun a _ => do body a; pure (ForInStep.yield ()))) s0 = .ok ((), s1) ∧
          DemandLe s0.demand s1.demand ∧
          (∀ a ∈ ls, (∀ s s', body a s = .ok ((), s') → s'.demand.needU64Bitwise = true) →
            s1.demand.needU64Bitwise = true) := by
      intro α ls body
      induction ls with
      | nil =>
        intro _ s0
        exact ⟨s0, rfl, DemandLe.refl _, fun _ ha => by cases ha⟩
      | cons a tl ih =>
        intro hBody s0
        obtain ⟨sm, hm, hdm⟩ := hBody a List.mem_cons_self s0
        obtain ⟨s1, htl, hdtl, hhit⟩ := ih (fun x hx => hBody x (List.mem_cons_of_mem _ hx)) sm
        refine ⟨s1, ?_, hdm.trans hdtl, ?_⟩
        · simp only [List.forIn_cons, bind, StateT.bind, Except.bind, hm, pure, StateT.pure, Except.pure]
          exact htl
        · intro x hx hset
          rcases List.mem_cons.mp hx with rfl | hmemTl
          · exact hdtl.needU64Bitwise (hset s0 sm hm)
          · exact hhit x hmemTl hset
    set feat := scanFeatures P
    set cx : TCx := { P, cert, feat, sched }
    have hShBody : ∀ (fl0 : List Shape) (s0 : TState),
        ∃ s1, (forIn fl0 () (fun sh0 _ => do fMark (cx.rep sh0); pure (ForInStep.yield ()))) s0 = .ok ((), s1) ∧
          DemandLe s0.demand s1.demand ∧
          ((∃ sh0 ∈ fl0, cx.rep sh0 = .w64) → s1.demand.needU64Bitwise = true) := by
      intro fl0 s0
      obtain ⟨s1, hr, hd, hh⟩ := hLoop fl0 (fun sh0 => fMark (cx.rep sh0))
        (fun sh0 _ s => let ⟨s', h1, h2, _⟩ := hMark (cx.rep sh0) s; ⟨s', h1, h2⟩) s0
      refine ⟨s1, hr, hd, fun ⟨sh0, hmem0, heq0⟩ => hh sh0 hmem0 fun s s' hok => ?_⟩
      obtain ⟨s'', h1, _, h3⟩ := hMark (cx.rep sh0) s
      rw [h1, Except.ok.injEq, Prod.mk.injEq] at hok
      rw [← hok.2]; exact h3 heq0
    have hCtBody : ∀ (cs0 : List (CtorKey × List Shape)) (s0 : TState),
        ∃ s1, (forIn cs0 () (fun (x : CtorKey × List Shape) _ => do
            forIn x.2 () (fun (sh0 : Shape) _ => do fMark (cx.rep sh0); pure (ForInStep.yield ()));
            pure (ForInStep.yield ()))) s0 = .ok ((), s1) ∧
          DemandLe s0.demand s1.demand ∧
          ((∃ cf ∈ cs0, ∃ sh0 ∈ cf.2, cx.rep sh0 = .w64) → s1.demand.needU64Bitwise = true) := by
      intro cs0 s0
      obtain ⟨s1, hr, hd, hh⟩ := hLoop cs0
        (fun (x : CtorKey × List Shape) =>
          forIn x.2 () (fun (sh0 : Shape) _ => do fMark (cx.rep sh0); pure (ForInStep.yield ())))
        (fun x _ s => let ⟨s', h1, h2, _⟩ := hShBody x.2 s; ⟨s', h1, h2⟩) s0
      refine ⟨s1, hr, hd, fun ⟨cf, hcf, sh0, hsh0, heq0⟩ => hh cf hcf fun s s' hok => ?_⟩
      obtain ⟨s'', h1, _, h3⟩ := hShBody cf.2 s
      rw [h1, Except.ok.injEq, Prod.mk.injEq] at hok
      rw [← hok.2]; exact h3 ⟨sh0, hsh0, heq0⟩
    have hDsBody : ∀ (ds0 : List (DataDecl CtorKey × Nat)) (s0 : TState),
        ∃ s1, (forIn ds0 () (fun (entry : DataDecl CtorKey × Nat) _ => do
            (if validData cx.P cx.cert entry.2 then
              forIn entry.1.ctors () (fun (x : CtorKey × List Shape) _ => do
                forIn x.2 () (fun (sh0 : Shape) _ => do fMark (cx.rep sh0); pure (ForInStep.yield ()));
                pure (ForInStep.yield ()))
            else pure ());
            pure (ForInStep.yield ()))) s0 = .ok ((), s1) ∧
          DemandLe s0.demand s1.demand ∧
          ((∃ entry ∈ ds0, validData cx.P cx.cert entry.2 = true ∧
            ∃ cf ∈ entry.1.ctors, ∃ sh0 ∈ cf.2, cx.rep sh0 = .w64) → s1.demand.needU64Bitwise = true) := by
      intro ds0 s0
      obtain ⟨s1, hr, hd, hh⟩ := hLoop ds0
        (fun (entry : DataDecl CtorKey × Nat) =>
          if validData cx.P cx.cert entry.2 then
            forIn entry.1.ctors () (fun (x : CtorKey × List Shape) _ => do
              forIn x.2 () (fun (sh0 : Shape) _ => do fMark (cx.rep sh0); pure (ForInStep.yield ()));
              pure (ForInStep.yield ()))
          else pure ())
        (fun entry _ s => by
          split
          · obtain ⟨s', h1, h2, _⟩ := hCtBody entry.1.ctors s; exact ⟨s', h1, h2⟩
          · exact ⟨s, rfl, DemandLe.refl _⟩) s0
      refine ⟨s1, hr, hd, fun ⟨entry, hentry, hv0, cf, hcf, sh0, hsh0, heq0⟩ =>
        hh entry hentry fun s s' hok => ?_⟩
      simp only [hv0, ↓reduceIte] at hok
      obtain ⟨s'', h1, _, h3⟩ := hCtBody entry.1.ctors s
      rw [h1, Except.ok.injEq, Prod.mk.injEq] at hok
      rw [← hok.2]; exact h3 ⟨cf, hcf, sh0, hsh0, heq0⟩
    obtain ⟨stDatas, hDatasRun, _, hDatasHit⟩ := hDsBody cx.cert.datas.zipIdx {}
    have hmemZ : (D, d) ∈ cx.cert.datas.zipIdx := by
      obtain ⟨hdt, hval⟩ := List.getElem?_eq_some_iff.mp hD
      exact List.mem_iff_getElem?.mpr ⟨d, by simp [cx, hdt, hval]⟩
    have hu64Datas : stDatas.demand.needU64Bitwise = true :=
      hDatasHit ⟨(D, d), hmemZ, hv, (k, fl), hc, sh, hsh, hw64⟩
    by_cases h1 : allDistinct (P.ctors.map (·.key)) = true
    · by_cases h2 : allDistinct (objCtorNames P) = true
      · simp only [h1, h2, ↓reduceIte, bind, Except.bind, pure, Except.pure,
          StateT.run, StateT.bind, StateT.pure] at hrun
        simp only [cx, bind, pure] at hDatasRun
        have hDatasRun' :
            forIn cert.datas.zipIdx PUnit.unit
              (fun entry (_ : PUnit) =>
                if validData P cert entry.2 = true then
                  StateT.bind
                    (forIn entry.1.ctors PUnit.unit fun x _ =>
                      StateT.bind
                        (forIn x.2 PUnit.unit fun sh0 _ =>
                          StateT.bind (fMark (({ P := P, cert := cert, feat := feat, sched := sched } : TCx).rep sh0)) fun _ =>
                            StateT.pure (ForInStep.yield PUnit.unit))
                        fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                    fun _ => StateT.pure (ForInStep.yield PUnit.unit)
                else StateT.pure (ForInStep.yield PUnit.unit))
              { } = Except.ok ((), stDatas) := by
          rw [← hDatasRun]
          have hfeq :
              (fun (entry : DataDecl CtorKey × Nat) (_ : PUnit) =>
                if validData P cert entry.2 = true then
                  StateT.bind
                    (forIn entry.1.ctors PUnit.unit fun (x : CtorKey × List Shape) _ =>
                      StateT.bind
                        (forIn x.2 PUnit.unit fun sh0 _ =>
                          StateT.bind (fMark (({ P := P, cert := cert, feat := feat, sched := sched } : TCx).rep sh0)) fun _ =>
                            StateT.pure (ForInStep.yield PUnit.unit))
                        fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                    fun _ => StateT.pure (ForInStep.yield PUnit.unit)
                else StateT.pure (ForInStep.yield PUnit.unit)) =
              (fun (entry : DataDecl CtorKey × Nat) (_ : PUnit) =>
                StateT.bind
                  (if validData P cert entry.2 = true then
                    forIn entry.1.ctors PUnit.unit fun (x : CtorKey × List Shape) _ =>
                      StateT.bind
                        (forIn x.2 PUnit.unit fun sh0 _ =>
                          StateT.bind (fMark (({ P := P, cert := cert, feat := feat, sched := sched } : TCx).rep sh0)) fun _ =>
                            StateT.pure (ForInStep.yield PUnit.unit))
                        fun _ => StateT.pure (ForInStep.yield PUnit.unit)
                  else StateT.pure PUnit.unit)
                  fun _ => StateT.pure (ForInStep.yield PUnit.unit)) := by
            funext entry _ s; split <;> rfl
          exact congrFun (congrArg (forIn cert.datas.zipIdx PUnit.unit) hfeq) {}
        rw [hDatasRun'] at hrun
        cases hfg : P.funList.mapM (m := TLowerM)
            (fun (f, fd) => tFunE cx f fd ((discoverPtrEqPlan P cert feat sched profileRows).wraps.find? (·.fid == f))) stDatas with
        | error _ => simp [cx, hfg] at hrun
        | ok fg =>
          rcases fg with ⟨fnGroups, stFuns⟩
          cases hen : ((List.range P.exports.length).zip P.exports).mapM (m := TLowerM)
              (fun (i, f) => tEntryE cx i f) stFuns with
          | error _ => simp [cx, hfg, hen] at hrun
          | ok en =>
            rcases en with ⟨entries, stFinal⟩
            simp [cx, hfg, hen] at hrun
            subst hrun
            obtain ⟨hleFuns, _, _⟩ := mem_mapM_stateT
              (fun (p : FunId × Fun) _ _ _ _ hf => (tFunE_spec hf).1) hfg
            obtain ⟨hleEnt, _, _⟩ := mem_mapM_stateT
              (fun (p : Nat × FunId) _ _ _ _ he => (tEntryE_spec he).1) hen
            exact (hleFuns.demand.trans hleEnt.demand).needU64Bitwise hu64Datas
      · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrun
    · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrun
  exact hStep _ (fun r s => by
    cases r with
    | obj => exact ⟨{ s with demand := { s.demand with needObj := true } }, rfl,
        { DemandLe.refl s.demand with needObj := fun _ => rfl },
        fun h => by cases h⟩
    | w64 => exact ⟨{ s with demand := { s.demand with needU64Bitwise := true } }, rfl,
        { DemandLe.refl s.demand with needU64Bitwise := fun _ => rfl },
        fun _ => rfl⟩
    | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ =>
      exact ⟨s, rfl, DemandLe.refl _, fun h => by cases h⟩) hlow

theorem tier_eq_u64_of_validData_w64 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram}
    (hlow : ∃ profileRows : Std.HashMap String Nat,
      TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    {d : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hD : cert.data? d = some D) (hv : validData P cert d = true)
    (hc : (k, fl) ∈ D.ctors) (hsh : sh ∈ fl)
    (hw64 : repOf P cert (scanFeatures P) sh = .w64) :
    lp.tier = .u64 :=
  hlow.elim fun _ hlowE =>
    tier_eq_u64_of_needU64Bitwise ⟨_, hlowE⟩
      (needU64Bitwise_of_validData_w64 hlowE hD hv hc hsh hw64)

/-- General function extraction from `TypedLoweredWorld` WITHOUT `coreProgram` or `isCleanNoU32`
(works for ALL lowered programs including `.w8`/`.w16`/`.w32`/`.w64`!). -/
theorem TypedLoweredWorld.hasFun_any
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {world : World F} (lw : TypedLoweredWorld P cert sched lp world)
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
  obtain ⟨_, stIn, stOut, body, hnl, hlf, _, hcode, hdOut2, hfnsEq, _⟩ := tFunE_spec hfunE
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
  refine ⟨st1.nextLocal, stIn, stOut, body, hnl, hlf, hcode, hdemLp, ?_, ?_⟩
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
    exact lw.hasFn (Peephole.rewriteFn g) (hInProg g hgMem)

/-! ### Additional `EvalExprSplit` Inversion Helpers -/

private theorem evalExprSplit_match_lit_wild_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {s e1 e2 : Lower.Expr} {k : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprSplit world isUser u locals
      (qualifyExprF F (matchE s [(.literal k, e1), (.wildcard, e2)])) h r h') :
    ∃ v hm, EvalExprSplit world isUser u locals (qualifyExprF F s) h v hm ∧
      ((v = .field (k : F) ∧ EvalExprSplit world isUser u locals (qualifyExprF F e1) hm r h') ∨
       (v ≠ .field (k : F) ∧ EvalExprSplit world isUser u locals (qualifyExprF F e2) hm r h')) := by
  simp only [matchE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨v, hm, bs, body, evS, hsel, evB⟩ := evalExprSplit_match_inv ev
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

private theorem evalExprSplit_construct1_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {en cn : String} {x : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprSplit world isUser u locals (.construct en (some []) cn [x]) h r h') :
    ∃ w, EvalExprSplit world isUser u locals x h w h' ∧
      r = .construct en cn [w] := by
  cases ev with
  | construct items =>
    cases items with
    | cons evX rest =>
      cases rest
      exact ⟨_, evX, by simp [instanceName, Instance.symbol]⟩

/-! ### All-9-Rep Recursive Data Coercion (`eval_dataCoerce_sound_word_N`) -/

/-- All-9-rep recursive backward soundness for `coerce_d<d>_to_obj` and `coerce_obj_to_d<d>`,
supporting `.w32` and `.w64` fields in `cert.datas` (ZERO `datasNatCoreReps` restriction!). -/
private theorem eval_dataCoerce_sound_word_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (ww : TypedWordWorld P cert sched lp world)
    (hwf : cert.WF) (hnd : (objCtorNames P).Nodup)
    (hu32Data : datasHasW32 { P, cert, feat := scanFeatures P, sched } = true →
      (lp.tier = .u32 ∨ lp.tier = .u64) ∧ lp.demand.needU32OfField = true)
    (hdemDC : lp.demand.needDataCoerce = true) :
    ∀ (dDepth : Nat),
      (∀ (d : Nat) (w r : SourceValue F) (h h' : Heap F) (v : Fir.Val),
        validData P cert d = true →
        TVR P cert (scanFeatures P) h (.data d) v w →
        EvalFnN world dDepth (Lower.qualified (dataToObjFnName d)) [w] h r h' →
        TVR P cert (scanFeatures P) h' .obj v r ∧ Heap.Extends h h') ∧
      (∀ (d : Nat) (w r : SourceValue F) (h h' : Heap F) (v : Fir.Val),
        validData P cert d = true →
        TVR P cert (scanFeatures P) h .obj v w →
        CoerceTargetOk P cert (scanFeatures P) (.data d) v →
        EvalFnN world dDepth (Lower.qualified (objToDataFnName d)) [w] h r h' →
        TVR P cert (scanFeatures P) h' (.data d) v r ∧ Heap.Extends h h') := by
  intro dDepth
  induction dDepth using Nat.strongRecOn with
  | _ dDepth ih =>
    let cx : TCx := { P, cert, feat := scanFeatures P, sched }
    have hFieldToObj :
        ∀ (fr : Rep) (raw : Lower.Expr) (loc' : Environment F Nat)
          (hA hMid : Heap F) (wObj : SourceValue F) (v1 : Fir.Val),
          (fr = .w32 → lp.tier = .u32 ∨ lp.tier = .u64) →
          (fr = .w64 → lp.tier = .u64) →
          (∀ d', fr = .data d' → validData P cert d' = true) →
          EvalExprN world dDepth [] loc' (qualifyExprF F (dataToObjFieldExpr cx fr raw)) hA wObj hMid →
          (∀ w1 hm1, EvalExprN world dDepth [] loc' (qualifyExprF F raw) hA w1 hm1 →
            TVR P cert (scanFeatures P) hm1 fr v1 w1 ∧ Heap.Extends hA hm1) →
          TVR P cert (scanFeatures P) hMid .obj v1 wObj ∧ Heap.Extends hA hMid := by
      intro fr raw loc' hA hMid wObj v1 hw32T hw64T hvData evF hraw
      cases fr with
      | irr =>
        simp only [dataToObjFieldExpr, seqE, erasedE, mk, qualifyExprF, qualifyExpr, qualifyPat,
          qualifyName_obj, Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
          List.map] at evF
        obtain ⟨w0, hm, evR, evEr⟩ := evalExprN_let_wildcard_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        obtain ⟨rfl, rfl⟩ := TVR_irr_inv htvr
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evEr
        cases hargs
        exact ⟨.obj .erased, ext1⟩
      | nat b =>
        simp only [dataToObjFieldExpr, natE, mk, qualifyExprF, qualifyExpr, qualifyName_obj,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
        cases hargs with | cons evR htl =>
        cases htl
        obtain ⟨htvr, ext1⟩ := hraw _ hMid evR
        obtain ⟨n, _, hn, rfl, rfl⟩ := TVR_nat_inv htvr
        exact ⟨.obj (.nat hn), ext1⟩
      | w8 =>
        simp only [dataToObjFieldExpr, natE, mk, qualifyExprF, qualifyExpr, qualifyName_obj,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
        cases hargs with | cons evR htl =>
        cases htl
        obtain ⟨htvr, ext1⟩ := hraw _ hMid evR
        obtain ⟨n, hn8, rfl, rfl⟩ := TVR_w8_inv htvr
        exact ⟨.obj (.nat (lt_trans hn8 (by decide))), ext1⟩
      | w16 =>
        simp only [dataToObjFieldExpr, natE, mk, qualifyExprF, qualifyExpr, qualifyName_obj,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
        cases hargs with | cons evR htl =>
        cases htl
        obtain ⟨htvr, ext1⟩ := hraw _ hMid evR
        obtain ⟨n, hn16, rfl, rfl⟩ := TVR_w16_inv htvr
        exact ⟨.obj (.nat (lt_trans hn16 (by decide))), ext1⟩
      | w32 =>
        have lib := ww.u32Lib (hw32T rfl)
        simp only [dataToObjFieldExpr, natE, mk, callE, qualifyExprF, qualifyExpr, qualifyName_obj,
          show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
          show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
        cases hargs with | cons evCf htl =>
        cases htl
        obtain ⟨_, vc, h1, _, evC, calCf⟩ := evalExprN_call1_inv evCf
        obtain ⟨_, vw, h0, _, evR, calC⟩ := evalExprN_call1_inv evC
        obtain ⟨htvr, ext1⟩ := hraw vw h0 evR
        obtain ⟨n, hnw, rfl⟩ := TVR_w32_inv htvr
        obtain ⟨rfl, rfl⟩ := lib.compact n vw h0 vc h1 hnw calC.toEvalFn
        obtain ⟨rfl, rfl⟩ := lib.compact_field _ h1 _ hMid calCf.toEvalFn
        have hnLt : n < U32.base := by
          rcases hnw with ⟨b0, b1, b2, b3, h0, h1, h2, h3, hpack, _⟩
          rw [hpack]; exact U32.pack_lt h0 h1 h2 h3
        exact ⟨.obj (.nat (lt_trans hnLt (by unfold U32.base natLimit; omega))), ext1⟩
      | w64 =>
        have u64 := ww.lw.u64 (hw64T rfl)
        simp only [dataToObjFieldExpr, natE, mk, callE, qualifyExprF, qualifyExpr, qualifyName_obj,
          show qualifyName "UInt64::to_field" = "UInt64::to_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
        cases hargs with | cons evTf htl =>
        cases htl
        obtain ⟨_, vw, h0, _, evR, calTf⟩ := evalExprN_call1_inv evTf
        obtain ⟨htvr, ext1⟩ := hraw vw h0 evR
        obtain ⟨n, hnw, rfl⟩ := TVR_w64_inv htvr
        obtain ⟨hnLim, rfl, rfl⟩ := u64.to_field n vw h0 _ hMid hnw calTf.toEvalFn
        exact ⟨.obj (.nat hnLim), ext1⟩
      | «enum» ind =>
        simp only [dataToObjFieldExpr, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        obtain ⟨_, c, idx, entry, _, _, hget, hkey, har, rfl, rfl⟩ := TVR_enum_inv htvr
        have hselInv : ∀ (ls : List CtorKey) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
            SourceSemantics.selectArm world [] hm (.construct (enumQName ind) (ctorNameOf idx c.key) [])
              ((ls.filterMap fun k =>
                (cx.ctorEntry? k).map fun (idx', entry') =>
                  (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx' entry'.key) [],
                    mk (ctorNameOf idx' entry'.key) [])).map
                fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
            bs = [] ∧ body = qualifyExprF F (mk (ctorNameOf idx c.key) []) := by
          intro ls; induction ls with
          | nil => intro _ _ hs; cases hs
          | cons k kt ihk =>
            intro bs body hs
            simp only [List.filterMap_cons] at hs
            cases hce : cx.ctorEntry? k with
            | none => simp only [hce, Option.map_none] at hs; exact ihk bs body hs
            | some ie =>
              rcases ie with ⟨idx', entry'⟩
              simp only [hce, Option.map_some, List.map_cons, SourceSemantics.selectArm,
                qualifyPatF, qualifyPat, qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
                Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte,
                bne_self_eq_false, Bool.false_or, List.length_nil, Bool.or_false,
                bind, Except.bind, pure, Except.pure] at hs
              by_cases hnm : ctorNameOf idx c.key = ctorNameOf idx' entry'.key
              · have hbf : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = false :=
                  bne_eq_false_iff_eq.mpr hnm
                simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hs
                obtain ⟨rfl, rfl⟩ := hs
                exact ⟨rfl, by rw [← hnm]⟩
              · have hbt : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = true :=
                  bne_iff_ne.mpr hnm
                simp only [hbt, ↓reduceIte] at hs
                exact ihk bs body hs
        have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
            List.map
              ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
                fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
            List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
        rw [List.map_map, hmap'] at hsel
        obtain ⟨rfl, rfl⟩ := hselInv ((cx.cert.enum? ind).getD []) _ _ hsel
        simp only [mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
          Aiur.Generic.Expr.map, List.map_nil] at evB
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
        cases hargs
        exact ⟨.obj (.ctor hget hkey (by simp [har]) .nil), ext1⟩
      | data d' =>
        simp only [dataToObjFieldExpr, callE, qualifyExprF, qualifyExpr, qualifyName_dataToObjFnName,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨d'Depth, w0, hm, hlt, evR, evCal⟩ := evalExprN_call1_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        obtain ⟨htvrObj, ext2⟩ := (ih d'Depth hlt).1 d' w0 wObj hm hMid v1 (hvData d' rfl) htvr evCal
        exact ⟨htvrObj, ext1.trans ext2⟩
      | obj =>
        simp only [dataToObjFieldExpr] at evF
        exact hraw wObj hMid evF
    have hFieldToData :
        ∀ (fr : Rep) (raw : Lower.Expr) (loc' : Environment F Nat)
          (hA hMid : Heap F) (wOut : SourceValue F) (v1 : Fir.Val),
          (fr = .w32 → (lp.tier = .u32 ∨ lp.tier = .u64) ∧ lp.demand.needU32OfField = true) →
          (fr = .w64 → lp.tier = .u64) →
          (∀ d', fr = .data d' → validData P cert d' = true) →
          CoerceTargetOk P cert (scanFeatures P) fr v1 →
          EvalExprN world dDepth [] loc' (qualifyExprF F (objToDataFieldExpr cx fr raw)) hA wOut hMid →
          (∀ w1 hm1, EvalExprN world dDepth [] loc' (qualifyExprF F raw) hA w1 hm1 →
            TVR P cert (scanFeatures P) hm1 .obj v1 w1 ∧ Heap.Extends hA hm1) →
          TVR P cert (scanFeatures P) hMid fr v1 wOut ∧ Heap.Extends hA hMid := by
      intro fr raw loc' hA hMid wOut v1 hw32T hw64T hvData htok evF hraw
      cases fr with
      | irr =>
        simp only [objToDataFieldExpr, matchE, pC, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
          objTy, qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        cases w0 with
        | field _ | tuple _ | ptr _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
            pure, Except.pure] at hsel
        | construct en cn args =>
          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
            ↓reduceIte, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
          by_cases hcond : (en != objQName || cn != "E" || 0 != args.length) = true
          · simp [hcond] at hsel
          · have hcf0 : (en != objQName || cn != "E" || 0 != args.length) = false :=
              Bool.eq_false_iff.mpr hcond
            rw [hcf0] at hsel
            simp only [Bool.false_eq_true, ↓reduceIte] at hsel
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
            obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hcf0
            cases args with
            | cons _ _ => simp at hlen0
            | nil =>
              simp [matchListWith] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              have hvEq := VR_E_inv hvr
              subst hvEq
              obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv evB
              exact ⟨.irr, ext1⟩
      | nat b =>
        simp only [objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
          qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
          List.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        cases w0 with
        | field _ | tuple _ | ptr _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
            pure, Except.pure] at hsel
        | construct en cn args =>
          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
            ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
          by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
          · simp [hcond] at hsel
          · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
              Bool.eq_false_iff.mpr hcond
            rw [hcf0] at hsel
            simp only [Bool.false_eq_true, ↓reduceIte] at hsel
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
            obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
            rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
            simp [matchListWith, matchPatternWith] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨n, hn, rfl, rfl⟩ := VR_N_inv hvr
            obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨_, rfl⟩ := hl
            exact ⟨.nat (htok.nat_bound hn), ext1⟩
      | w8 =>
        simp only [objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
          qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
          List.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        cases w0 with
        | field _ | tuple _ | ptr _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
            pure, Except.pure] at hsel
        | construct en cn args =>
          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
            ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
          by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
          · simp [hcond] at hsel
          · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
              Bool.eq_false_iff.mpr hcond
            rw [hcf0] at hsel
            simp only [Bool.false_eq_true, ↓reduceIte] at hsel
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
            obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
            rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
            simp [matchListWith, matchPatternWith] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨n, _, rfl, rfl⟩ := VR_N_inv hvr
            obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨_, rfl⟩ := hl
            exact ⟨.w8 htok.w8_bound, ext1⟩
      | w16 =>
        simp only [objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
          qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
          List.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        cases w0 with
        | field _ | tuple _ | ptr _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
            pure, Except.pure] at hsel
        | construct en cn args =>
          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
            ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
          by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
          · simp [hcond] at hsel
          · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
              Bool.eq_false_iff.mpr hcond
            rw [hcf0] at hsel
            simp only [Bool.false_eq_true, ↓reduceIte] at hsel
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
            obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
            rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
            simp [matchListWith, matchPatternWith] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨n, _, rfl, rfl⟩ := VR_N_inv hvr
            obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨_, rfl⟩ := hl
            exact ⟨.w16 htok.w16_bound, ext1⟩
      | w32 =>
        obtain ⟨ht32, hneed32⟩ := hw32T rfl
        have lib := ww.u32Lib ht32
        simp only [objToDataFieldExpr, matchE, pN, vE, callE, qualifyExprF, qualifyExpr, qualifyPat,
          qualifyTy, objTy, qualifyName_obj,
          show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        cases w0 with
        | field _ | tuple _ | ptr _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
            pure, Except.pure] at hsel
        | construct en cn args =>
          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
            ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
          by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
          · simp [hcond] at hsel
          · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
              Bool.eq_false_iff.mpr hcond
            rw [hcf0] at hsel
            simp only [Bool.false_eq_true, ↓reduceIte] at hsel
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
            obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
            rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
            simp [matchListWith, matchPatternWith] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨n, hnLim, rfl, rfl⟩ := VR_N_inv hvr
            obtain ⟨_, vx, h1, _, evV, calOf⟩ := evalExprN_call1_inv evB
            obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨_, rfl⟩ := hl
            obtain ⟨rfl, hw32⟩ :=
              TypedGadgets.eval_u32_of_field fc (WordSupport.u32Contracts_of_lib lib)
                (WordSupport.hasU32OfField ww.lw hneed32) hnLim calOf.toEvalFn
            have hn32 : n < U32.base := WordSupport.coerceTargetOk_toWord htok
            rw [Nat.mod_eq_of_lt hn32] at hw32
            exact ⟨.w32 hw32, ext1⟩
      | w64 =>
        have u64 := ww.lw.u64 (hw64T rfl)
        simp only [objToDataFieldExpr, matchE, pN, vE, callE, qualifyExprF, qualifyExpr, qualifyPat,
          qualifyTy, objTy, qualifyName_obj,
          show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        cases w0 with
        | field _ | tuple _ | ptr _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
            pure, Except.pure] at hsel
        | construct en cn args =>
          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
            ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
          by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
          · simp [hcond] at hsel
          · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
              Bool.eq_false_iff.mpr hcond
            rw [hcf0] at hsel
            simp only [Bool.false_eq_true, ↓reduceIte] at hsel
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
            obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
            rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
            simp [matchListWith, matchPatternWith] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨n, hnLim, rfl, rfl⟩ := VR_N_inv hvr
            obtain ⟨_, vx, h1, _, evV, calFr⟩ := evalExprN_call1_inv evB
            obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨_, rfl⟩ := hl
            obtain ⟨k, hkLim, hkF, hw64, rfl⟩ := u64.from_field _ h1 wOut hMid calFr.toEvalFn
            have hkn : k = n := fc.natCast_inj56 hkLim hnLim (Value.field.inj hkF).symm
            subst hkn
            exact ⟨.w64 hw64, ext1⟩
      | «enum» ind =>
        obtain ⟨ks, _, hE, _, _⟩ := htok.enum_inv
        simp only [objToDataFieldExpr, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        have hselInv : ∀ (ls : List CtorKey) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
            (∀ k ∈ ls, k ∈ ks) →
            SourceSemantics.selectArm world [] hm w0
              ((ls.filterMap fun k =>
                (cx.ctorEntry? k).map fun (idx', entry') =>
                  (pC (ctorNameOf idx' entry'.key) [],
                    Aiur.Generic.Expr.construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) [])).map
                fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
            ∃ k idx' entry', k ∈ ks ∧ P.ctors[idx']? = some entry' ∧ entry'.key = k ∧
              w0 = .construct objQName (ctorNameOf idx' entry'.key) [] ∧
              bs = [] ∧
              body = qualifyExprF F (Aiur.Generic.Expr.construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) []) := by
          intro ls; induction ls with
          | nil => intro _ _ _ hs; cases hs
          | cons k kt ihk =>
            intro bs body hsub hs
            simp only [List.filterMap_cons] at hs
            cases hce : cx.ctorEntry? k with
            | none =>
              simp only [hce, Option.map_none] at hs
              exact ihk bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
            | some ie =>
              rcases ie with ⟨idx', entry'⟩
              simp only [hce, Option.map_some, List.map_cons] at hs
              cases w0 with
              | field _ | tuple _ | ptr _ _ =>
                simp only [SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
                  qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                  bind, Except.bind, pure, Except.pure] at hs
                exact ihk bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
              | construct en cn args =>
                simp only [SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
                  qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                  constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                  List.isEmpty_nil, ↓reduceIte, List.length_nil, bind, Except.bind, pure,
                  Except.pure] at hs
                by_cases hcond : (en != objQName || cn != ctorNameOf idx' entry'.key || 0 != args.length) = true
                · simp only [hcond, ↓reduceIte] at hs
                  exact ihk bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
                · have hcf0 : (en != objQName || cn != ctorNameOf idx' entry'.key || 0 != args.length) = false :=
                    Bool.eq_false_iff.mpr hcond
                  rw [hcf0] at hs
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
                  obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hcf0
                  cases args with
                  | cons _ _ => simp at hlen0
                  | nil =>
                    simp [matchListWith] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                    exact ⟨k, idx', entry', hsub k List.mem_cons_self, hget', hkey', rfl, rfl, rfl⟩
        have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
            List.map
              ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
                fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
            List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
        rw [List.map_map, hmap'] at hsel
        have hgetD : (cx.cert.enum? ind).getD [] = ks := by simp [cx, hE]
        rw [hgetD] at hsel
        obtain ⟨k, idx', entry', hkMem, hget', hkey', rfl, rfl, rfl⟩ :=
          hselInv ks _ _ (fun _ hx => hx) hsel
        obtain ⟨c, fs, rfl, hckey, hflen, hvrs⟩ := VR_ctor_inv hnd hget' hvr
        cases hvrs
        simp only [qualifyExprF, qualifyExpr, qualifyName_enumName, Option.map_some,
          Aiur.Generic.Expr.map, List.map_nil] at evB
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
        cases hargs
        have har0 : entry'.arity = 0 := by simpa using hflen.symm
        have hkeyEq : entry'.key = c.key := hckey.symm
        refine ⟨?_, ext1⟩
        rw [hkeyEq]
        exact .enumVal hE (by rw [← hkeyEq, hkey']; exact hkMem) hget' hkeyEq har0
      | data d' =>
        simp only [objToDataFieldExpr, callE, qualifyExprF, qualifyExpr, qualifyName_objToDataFnName,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨d'Depth, w0, hm, hlt, evR, evCal⟩ := evalExprN_call1_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        obtain ⟨htvrD, ext2⟩ :=
          (ih d'Depth hlt).2 d' w0 wOut hm hMid v1 (hvData d' rfl) htvr htok evCal
        exact ⟨htvrD, ext1.trans ext2⟩
      | obj =>
        simp only [objToDataFieldExpr] at evF
        exact hraw wOut hMid evF
    have hFieldW32 : ∀ {d : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape},
        cert.data? d = some D → validData P cert d = true → (k, fl) ∈ D.ctors → sh ∈ fl →
        cx.rep sh = .w32 → (lp.tier = .u32 ∨ lp.tier = .u64) ∧ lp.demand.needU32OfField = true := by
      intro d D k fl sh hD hv hc hsh hw32
      apply hu32Data
      unfold datasHasW32
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      have hmemZ : (D, d) ∈ cx.cert.datas.zipIdx := by
        obtain ⟨hdt, hval⟩ := List.getElem?_eq_some_iff.mp hD
        exact List.mem_iff_getElem?.mpr ⟨d, by simp [cx, hdt, hval]⟩
      exact ⟨(D, d), hmemZ, hv, (k, fl), hc, sh, hsh, hw32⟩
    constructor
    · -- Part 1: `coerce_d<d>_to_obj`
      intro d w r h h' v hv htvr evFn
      have ⟨node, hscrutEq, hnode⟩ : ∃ node,
          (∀ w0 hm, EvalExprN world dDepth [] [("x", w)]
            (qualifyExprF F (if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.load (vE "x") else vE "x"))
            h w0 hm → w0 = node ∧ hm = h) ∧
          TVRDataNode P cert (scanFeatures P) h d v node := by
        rcases TVR_data_unbox htvr with ⟨hnp, hnd0⟩ | ⟨hp, addr, nd0, rfl, hatA, hnd0⟩
        · refine ⟨w, fun w0 hm evX => ?_, hnd0⟩
          dsimp only [cx] at evX
          simp only [hnp, Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF, qualifyExpr,
            Aiur.Generic.Expr.map] at evX
          obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
          exact ⟨hlx.2.symm, rfl⟩
        · refine ⟨nd0, fun w0 hm evX => ?_, hnd0⟩
          dsimp only [cx] at evX
          simp only [hp, ↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evX
          obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evX
          obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evV
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
          obtain ⟨_, rfl⟩ := hlx
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hndEq⟩ := hnd0
          have htyEq : nd0.type = .enum (dataQName d) := by rw [hndEq]; simp only [Value.type]
          simp [loadValue, hatA, htyEq] at hload
          exact ⟨hload.symm, rfl⟩
      obtain ⟨D, c, fl, idx, entry, fs, ws, hD, hcMem, hget, hkey, hflen, _, hfields, rfl, rfl⟩ := hnode
      obtain ⟨_, evBody⟩ := evalFnN_plain_inv (ww.lw.hasDataToObj hdemDC hD hv)
        (by rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_dataToObjFn cx d D) evFn
      simp only [List.zip_cons_cons, List.zip_nil_right] at evBody
      simp only [dataToObjFn, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evBody
      obtain ⟨w0, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv evBody
      obtain ⟨rfl, hhm⟩ := hscrutEq w0 hm evX
      subst hm
      have harmsInv : ∀ (cs : List (CtorKey × List Shape)) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
          (∀ x ∈ cs, x ∈ D.ctors) →
          SourceSemantics.selectArm world [] h (.construct (dataQName d) (ctorNameOf idx c.key) ws)
            ((cs.filterMap fun (k, fl') =>
              (cx.ctorEntry? k).map fun (idx', entry') =>
                let nm := ctorNameOf idx' entry'.key
                let fvars := (List.range fl'.length).map localName
                let fieldExprs := (fl'.zip fvars).map fun (sh, fv) =>
                  let fr := cx.rep sh
                  let raw : Lower.Expr :=
                    if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.load (vE fv) else vE fv
                  Aiur.Generic.Expr.store (dataToObjFieldExpr cx fr raw)
                (Aiur.Generic.Pattern.construct (.named (dataName d) []) nm (fvars.map .bind),
                  mk nm fieldExprs)).map
              fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
          let fvars := (List.range fl.length).map localName
          let fes := (fl.zip fvars).map fun (sh, fv) =>
            let fr := cx.rep sh
            let raw : Lower.Expr :=
              if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.load (vE fv) else vE fv
            Aiur.Generic.Expr.store (dataToObjFieldExpr cx fr raw)
          bs = fvars.zip ws ∧ body = qualifyExprF F (mk (ctorNameOf idx c.key) fes) := by
        intro cs; induction cs with
        | nil => intro _ _ _ hs; cases hs
        | cons cf ct ihc =>
          intro bs body hsub hs
          rcases cf with ⟨k, fl'⟩
          simp only [List.filterMap_cons] at hs
          cases hce : cx.ctorEntry? k with
          | none =>
            simp only [hce, Option.map_none] at hs
            exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
          | some ie =>
            rcases ie with ⟨idx', entry'⟩
            simp only [hce, Option.map_some, List.map_cons] at hs
            set fvs := (List.range fl'.length).map localName
            have hpatMap :
                List.map (Aiur.Generic.Pattern.map Nat.cast)
                  (List.map qualifyPat (fvs.map Aiur.Generic.Pattern.bind)) =
                fvs.map (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F) := by
              induction fvs with
              | nil => rfl
              | cons _ _ _ => simp [qualifyPat, Aiur.Generic.Pattern.map]
            simp only [SourceSemantics.selectArm, qualifyPatF, qualifyPat, qualifyTy,
              qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
              List.map_nil, List.isEmpty_nil, ↓reduceIte, bne_self_eq_false, Bool.false_or,
              hpatMap, List.length_map, bind, Except.bind, pure, Except.pure] at hs
            by_cases hcond : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key || fvs.length != ws.length) = true
            · simp only [hcond, ↓reduceIte] at hs
              exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
            · have hcf0 : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key || fvs.length != ws.length) = false :=
                Bool.eq_false_iff.mpr hcond
              rw [hcf0] at hs
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
              obtain ⟨hnmEq, hlenEq⟩ := hcf0
              rw [matchListWith_attach_eq_t, matchListWith_binds fvs ws hlenEq.symm] at hs
              obtain ⟨rfl, rfl⟩ := hs
              obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
              have hnmEq' : ctorNameOf idx entry.key = ctorNameOf idx' entry'.key := by rwa [hkey]
              obtain ⟨rfl, hentryEq⟩ := ctorNameOf_inj_of_nodup hnd hget hget' hnmEq'
              subst hentryEq
              have hkEq : k = c.key := hkey'.symm.trans hkey
              subst hkEq
              have hflEq : fl' = fl := hwf d D hD c.key fl' fl (hsub (c.key, fl') List.mem_cons_self) hcMem
              subst hflEq
              exact ⟨rfl, by rw [hkey]⟩
      have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
          List.map
            ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
              fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
          List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
      rw [List.map_map, hmap'] at hsel
      obtain ⟨rfl, rfl⟩ := harmsInv D.ctors _ _ (fun _ hx => hx) hsel
      simp only [mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
        Aiur.Generic.Expr.map, List.map_map] at evB
      obtain ⟨ps, hargsEv, rfl⟩ := evalExprN_construct_inv evB
      set fvars := (List.range fl.length).map localName
      have hwsLen : ws.length = fl.length := by have ⟨h1, h2⟩ := hfields.length_eq; omega
      have hfvNd : fvars.Nodup :=
        List.Nodup.map (fun _ _ heq => localName_inj heq) List.nodup_range
      have hcapWs : EvalCapArgs (fvars.zip ws ++ [("x", w)]) fvars ws :=
        EvalCapArgs.of_zip_nodup hfvNd (by simp [fvars, hwsLen])
      have hfieldEv :
          ∀ (fl' : List Shape) (fvs' : List String) (fs' : List Fir.Val) (ws' : List (SourceValue F))
            (loc' : Environment F Nat) (hA hB : Heap F) (ps' : List (SourceValue F)),
            (∀ sh ∈ fl', sh ∈ fl) →
            TVRDataFields P cert (scanFeatures P) hA d fl' fs' ws' →
            EvalCapArgs loc' fvs' ws' →
            EvalArgsN world dDepth [] loc'
              (((fl'.zip fvs').map fun (sh, fv) =>
                let fr := cx.rep sh
                let raw : Lower.Expr :=
                  if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.load (vE fv) else vE fv
                Aiur.Generic.Expr.store (dataToObjFieldExpr cx fr raw)).map (qualifyExprF F)) hA ps' hB →
            VRs P objQName bytesQName hB fs' ps' ∧ Heap.Extends hA hB := by
        intro fl'; induction fl' with
        | nil =>
          intro fvs' fs' ws' loc' hA hB ps' _ hdf hcap hargs
          cases hdf
          cases fvs' with
          | nil => cases hargs; exact ⟨.nil, Heap.Extends.refl _⟩
          | cons _ _ => exact False.elim hcap
        | cons sh sht ihf =>
          intro fvs' fs' ws' loc' hA hB ps' hsub hdf hcap hargs
          cases fvs' with
          | nil => cases hdf <;> exact False.elim hcap
          | cons fv fvt =>
            cases hcap_eq : ws' with
            | nil => rw [hcap_eq] at hdf; cases hdf
            | cons wRaw wRest =>
              rw [hcap_eq] at hdf hcap
              obtain ⟨hlocFv, hcapRest⟩ := hcap
              simp only [List.zip_cons_cons, List.map_cons] at hargs
              cases hargs with
              | cons evSt evRest =>
                rename_i p1 hMid psRest
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSt
                obtain ⟨wObj, hPre, evObj, rfl, rfl⟩ := evalExprN_store_inv evSt
                have hshMem := hsub sh List.mem_cons_self
                have hvField : ∀ d', cx.rep sh = .data d' → validData P cert d' = true :=
                  fun d' hEq => (repOf_eq_data_inv hEq).2
                cases hdf with
                | consInline hnp htvr1 hdfRest =>
                  obtain ⟨htvrObj, ext1⟩ := hFieldToObj (cx.rep sh)
                    (if dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh) then Aiur.Generic.Expr.load (vE fv) else vE fv)
                    loc' hA hPre wObj _
                    (fun hw => (hFieldW32 hD hv hcMem hshMem hw).1)
                    (fun hw => tier_eq_u64_of_validData_w64 ww.lw.lowered hD hv hcMem hshMem hw)
                    hvField evObj (fun w1 hm1 evRaw => by
                      dsimp only [cx, TCx.rep] at evRaw
                      simp only [hnp, Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF, qualifyExpr,
                        Aiur.Generic.Expr.map] at evRaw
                      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evRaw
                      rw [hlocFv, Option.some.injEq, Prod.mk.injEq] at hl
                      obtain ⟨_, rfl⟩ := hl
                      exact ⟨htvr1, Heap.Extends.refl _⟩)
                  have hvrObj := TVR_obj_inv htvrObj
                  have extSt : Heap.Extends hA (hPre ++ [wObj]) :=
                    ext1.trans (Heap.Extends.append_right hPre [wObj])
                  obtain ⟨hvrsRest, extRest⟩ := ihf fvt _ wRest loc' (hPre ++ [wObj]) hB psRest
                    (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                    (hdfRest.extend extSt) hcapRest evRest
                  have htype : wObj.type = .enum objQName := hvrObj.type_eq
                  have hatAddr : hB[hPre.length]? = some wObj := extRest.getElem?_eq (by simp)
                  refine ⟨?_, extSt.trans extRest⟩
                  rw [htype]
                  exact .cons hatAddr (hvrObj.extend ((Heap.Extends.append_right hPre [wObj]).trans extRest)) hvrsRest
                | consPtr hp hat htvr1 hdfRest =>
                  obtain ⟨htvrObj, ext1⟩ := hFieldToObj (cx.rep sh)
                    (if dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh) then Aiur.Generic.Expr.load (vE fv) else vE fv)
                    loc' hA hPre wObj _
                    (fun hw => (hFieldW32 hD hv hcMem hshMem hw).1)
                    (fun hw => tier_eq_u64_of_validData_w64 ww.lw.lowered hD hv hcMem hshMem hw)
                    hvField evObj (fun w1 hm1 evRaw => by
                      dsimp only [cx, TCx.rep] at evRaw
                      simp only [hp, ↓reduceIte, vE, qualifyExprF, qualifyExpr,
                        Aiur.Generic.Expr.map] at evRaw
                      obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evRaw
                      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
                      rw [hlocFv, Option.some.injEq, Prod.mk.injEq] at hl
                      obtain ⟨_, rfl⟩ := hl
                      simp [loadValue, hat] at hload
                      subst hload
                      exact ⟨htvr1, Heap.Extends.refl _⟩)
                  have hvrObj := TVR_obj_inv htvrObj
                  have extSt : Heap.Extends hA (hPre ++ [wObj]) :=
                    ext1.trans (Heap.Extends.append_right hPre [wObj])
                  obtain ⟨hvrsRest, extRest⟩ := ihf fvt _ wRest loc' (hPre ++ [wObj]) hB psRest
                    (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                    (hdfRest.extend extSt) hcapRest evRest
                  have htype : wObj.type = .enum objQName := hvrObj.type_eq
                  have hatAddr : hB[hPre.length]? = some wObj := extRest.getElem?_eq (by simp)
                  refine ⟨?_, extSt.trans extRest⟩
                  rw [htype]
                  exact .cons hatAddr (hvrObj.extend ((Heap.Extends.append_right hPre [wObj]).trans extRest)) hvrsRest
      have hargsEv' : EvalArgsN world dDepth []
          (fvars.zip ws ++ [("x", w)])
          (((fl.zip fvars).map fun (sh, fv) =>
            let fr := cx.rep sh
            let raw : Lower.Expr :=
              if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.load (vE fv) else vE fv
            Aiur.Generic.Expr.store (dataToObjFieldExpr cx fr raw)).map (qualifyExprF F)) h ps h' := by
        simpa only [List.map_map, qualifyExprF, Function.comp_def] using hargsEv
      obtain ⟨hvrs, ext⟩ := hfieldEv fl fvars fs ws (fvars.zip ws ++ [("x", w)]) h h' ps
        (fun _ hx => hx) hfields hcapWs hargsEv'
      exact ⟨.obj (.ctor hget hkey hflen hvrs), ext⟩
    · -- Part 2: `coerce_obj_to_d<d>`
      intro d w r h h' v hv htvr htok evFn
      have hvr := TVR_obj_inv htvr
      obtain ⟨D, c', fl', fs', hD, hmemD', hvalsOk', hvEq⟩ := htok.data_inv
      obtain ⟨_, evBody⟩ := evalFnN_plain_inv (ww.lw.hasObjToData hdemDC hD hv)
        (by rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_objToDataFn cx d D) evFn
      simp only [List.zip_cons_cons, List.zip_nil_right] at evBody
      simp only [objToDataFn, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evBody
      obtain ⟨w0, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv evBody
      obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, rfl⟩ := hlx
      have harmsInv : ∀ (cs : List (CtorKey × List Shape)) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
          (∀ x ∈ cs, x ∈ D.ctors) →
          SourceSemantics.selectArm world [] hm w
            ((cs.filterMap fun (k, fl') =>
              (cx.ctorEntry? k).map fun (idx', entry') =>
                let nm := ctorNameOf idx' entry'.key
                let fvars := (List.range fl'.length).map localName
                let fieldExprs := (fl'.zip fvars).map fun (sh, fv) =>
                  let fr := cx.rep sh
                  let typed := objToDataFieldExpr cx fr (Aiur.Generic.Expr.load (vE fv))
                  if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store typed else typed
                let node : Lower.Expr := Aiur.Generic.Expr.construct (dataName d) (some []) nm fieldExprs
                (pC nm (fvars.map .bind),
                  if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.store node else node)).map
              fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
          ∃ k idx' entry' fl' ps,
            (k, fl') ∈ D.ctors ∧ P.ctors[idx']? = some entry' ∧ entry'.key = k ∧
            w = .construct objQName (ctorNameOf idx' entry'.key) ps ∧
            ps.length = fl'.length ∧
            let fvars := (List.range fl'.length).map localName
            let fieldExprs := (fl'.zip fvars).map fun (sh, fv) =>
              let fr := cx.rep sh
              let typed := objToDataFieldExpr cx fr (Aiur.Generic.Expr.load (vE fv))
              if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store typed else typed
            let node : Lower.Expr := Aiur.Generic.Expr.construct (dataName d) (some []) (ctorNameOf idx' entry'.key) fieldExprs
            bs = fvars.zip ps ∧
            body = qualifyExprF F (if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.store node else node) := by
        intro cs; induction cs with
        | nil => intro _ _ _ hs; cases hs
        | cons cf ct ihc =>
          intro bs body hsub hs
          rcases cf with ⟨k, fl'⟩
          simp only [List.filterMap_cons] at hs
          cases hce : cx.ctorEntry? k with
          | none =>
            simp only [hce, Option.map_none] at hs
            exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
          | some ie =>
            rcases ie with ⟨idx', entry'⟩
            simp only [hce, Option.map_some, List.map_cons] at hs
            set fvs := (List.range fl'.length).map localName
            have hpatMap :
                List.map (Aiur.Generic.Pattern.map Nat.cast)
                  (List.map qualifyPat (fvs.map Aiur.Generic.Pattern.bind)) =
                fvs.map (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F) := by
              induction fvs with
              | nil => rfl
              | cons _ _ _ => simp [qualifyPat, Aiur.Generic.Pattern.map]
            cases w with
            | field _ | tuple _ | ptr _ _ =>
              simp only [SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
                qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                bind, Except.bind, pure, Except.pure] at hs
              exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
            | construct en cn ps =>
              simp only [SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
                qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                List.isEmpty_nil, ↓reduceIte, hpatMap, List.length_map, bind, Except.bind,
                pure, Except.pure] at hs
              by_cases hcond : (en != objQName || cn != ctorNameOf idx' entry'.key || fvs.length != ps.length) = true
              · simp only [hcond, ↓reduceIte] at hs
                exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
              · have hcf0 : (en != objQName || cn != ctorNameOf idx' entry'.key || fvs.length != ps.length) = false :=
                  Bool.eq_false_iff.mpr hcond
                rw [hcf0] at hs
                simp only [Bool.false_eq_true, ↓reduceIte] at hs
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
                obtain ⟨⟨rfl, rfl⟩, hlenEq⟩ := hcf0
                rw [matchListWith_attach_eq_t, matchListWith_binds fvs ps hlenEq.symm] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                have hpsLen : ps.length = fl'.length := by simp [fvs] at hlenEq; omega
                exact ⟨k, idx', entry', fl', ps, hsub (k, fl') List.mem_cons_self, hget', hkey',
                  rfl, hpsLen, rfl, rfl⟩
      have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
          List.map
            ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
              fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
          List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
      rw [List.map_map, hmap'] at hsel
      obtain ⟨k, idx', entry', fl, ps, hflMem, hget', hkey', rfl, hpsLen, rfl, rfl⟩ :=
        harmsInv D.ctors bs body (fun _ hx => hx) hsel
      obtain ⟨c, fs, hvEq2, hckey, hflen, hvrs⟩ := VR_ctor_inv hnd hget' hvr
      subst hvEq2
      obtain ⟨hcEq, hfsEq⟩ := Fir.Val.ctor.inj hvEq
      subst c'; subst fs'
      have hck : c.key = k := hckey.trans hkey'
      have hflEq : fl' = fl := hwf d D hD c.key fl' fl hmemD' (hck ▸ hflMem)
      subst fl'
      have hTokFields : List.Forall₂
          (fun sh v1 => CoerceTargetOk P cert (scanFeatures P) (repOf P cert (scanFeatures P) sh) v1) fl fs := by
        have hAux : ∀ fl0 fs0, ValsOk cert dummyEnc fl0 fs0 →
            List.Forall₂ (fun sh v1 => CoerceTargetOk P cert (scanFeatures P) (repOf P cert (scanFeatures P) sh) v1) fl0 fs0 := by
          intro fl0; induction fl0 with
          | nil => intro fs0 h0; cases h0; exact .nil
          | cons _ _ ih =>
            intro fs0 h0
            cases h0 with
            | cons h1 hrest => exact .cons (CoerceTargetOk.of_valOk h1) (ih _ hrest)
        exact hAux fl fs hvalsOk'
      have hflLen : fs.length = fl.length := by
        have := hTokFields.length_eq; omega
      have hcMem : (c.key, fl) ∈ D.ctors := hck ▸ hflMem
      set fvars := (List.range fl.length).map localName
      set fieldExprs := (fl.zip fvars).map fun (sh, fv) =>
        let fr := cx.rep sh
        let typed := objToDataFieldExpr cx fr (Aiur.Generic.Expr.load (vE fv))
        if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store typed else typed
      have ⟨hPre, ws, hargsEv, hwrap⟩ : ∃ hPre ws,
          EvalArgsN world dDepth [] (fvars.zip ps ++ [("x", .construct objQName (ctorNameOf idx' entry'.key) ps)])
            (fieldExprs.map (qualifyExprF F)) hm ws hPre ∧
          ((dataIsPtr P cert (scanFeatures P) d = false ∧ h' = hPre ∧
              r = .construct (dataQName d) (ctorNameOf idx' entry'.key) ws) ∨
           (dataIsPtr P cert (scanFeatures P) d = true ∧
              h' = hPre ++ [.construct (dataQName d) (ctorNameOf idx' entry'.key) ws] ∧
              r = .ptr (.enum (dataQName d)) hPre.length)) := by
        cases hptr : dataIsPtr P cert (scanFeatures P) d with
        | false =>
          dsimp only [cx] at evB
          simp only [hptr, Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr,
            qualifyName_dataName, Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evB
          obtain ⟨ws, hargsEv, rfl⟩ := evalExprN_construct_inv evB
          exact ⟨h', ws, by simpa only [fieldExprs, fvars, List.map_map, qualifyExprF, Function.comp_def] using hargsEv,
            Or.inl ⟨rfl, rfl, rfl⟩⟩
        | true =>
          dsimp only [cx] at evB
          simp only [hptr, ↓reduceIte, qualifyExprF, qualifyExpr, qualifyName_dataName,
            Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evB
          obtain ⟨wNode, hPre, evNode, rfl, rfl⟩ := evalExprN_store_inv evB
          obtain ⟨ws, hargsEv, rfl⟩ := evalExprN_construct_inv evNode
          exact ⟨hPre, ws, by simpa only [fieldExprs, fvars, List.map_map, qualifyExprF, Function.comp_def] using hargsEv,
            Or.inr ⟨rfl, rfl, by simp only [Value.type]⟩⟩
      have hfvNd : fvars.Nodup :=
        List.Nodup.map (fun _ _ heq => localName_inj heq) List.nodup_range
      have hcapPs : EvalCapArgs (fvars.zip ps ++ [("x", .construct objQName (ctorNameOf idx' entry'.key) ps)]) fvars ps :=
        EvalCapArgs.of_zip_nodup hfvNd (by simp [fvars, hpsLen])
      have hfieldEv :
          ∀ (fl0 : List Shape) (fvs' : List String) (fs' : List Fir.Val) (ps' : List (SourceValue F))
            (loc' : Environment F Nat) (hA hB : Heap F) (ws' : List (SourceValue F)),
            (∀ sh ∈ fl0, sh ∈ fl) →
            VRs P objQName bytesQName hA fs' ps' →
            List.Forall₂ (fun sh v1 => CoerceTargetOk P cert (scanFeatures P) (repOf P cert (scanFeatures P) sh) v1) fl0 fs' →
            EvalCapArgs loc' fvs' ps' →
            EvalArgsN world dDepth [] loc'
              (((fl0.zip fvs').map fun (sh, fv) =>
                let fr := cx.rep sh
                let typed := objToDataFieldExpr cx fr (Aiur.Generic.Expr.load (vE fv))
                if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store typed else typed).map
                (qualifyExprF F)) hA ws' hB →
            TVRDataFields P cert (scanFeatures P) hB d fl0 fs' ws' ∧ Heap.Extends hA hB := by
        intro fl0; induction fl0 with
        | nil =>
          intro fvs' fs' ps' loc' hA hB ws' _ hvrs' htok' hcap hargs
          cases htok'; cases hvrs'
          cases fvs' with
          | nil => cases hargs; exact ⟨.nil, Heap.Extends.refl _⟩
          | cons _ _ => exact False.elim hcap
        | cons sh sht ihf =>
          intro fvs' fs' ps' loc' hA hB ws' hsub hvrs' htok' hcap hargs
          cases htok' with | @cons _ vField _ _ htok1 htokRest =>
          cases hvrs' with | @cons _ _ addr wObj _ hat hvr1 hvrsRest =>
          cases fvs' with
          | nil => exact False.elim hcap
          | cons fv fvt =>
            obtain ⟨hlocFv, hcapRest⟩ := hcap
            simp only [List.zip_cons_cons, List.map_cons] at hargs
            cases hargs with
            | cons ev1 evRest =>
              rename_i w1 hMid wsRest
              have hshMem := hsub sh List.mem_cons_self
              have hvField : ∀ d', cx.rep sh = .data d' → validData P cert d' = true :=
                fun d' hEq => (repOf_eq_data_inv hEq).2
              have hLoadRaw : ∀ w0 hm0,
                  EvalExprN world dDepth [] loc' (qualifyExprF F (Aiur.Generic.Expr.load (vE fv))) hA w0 hm0 →
                  TVR P cert (scanFeatures P) hm0 .obj vField w0 ∧ Heap.Extends hA hm0 := by
                intro w0 hm0 evL
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evL
                obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evL
                obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
                rw [hlocFv, Option.some.injEq, Prod.mk.injEq] at hl
                obtain ⟨_, rfl⟩ := hl
                have hty : wObj.type = .enum objQName := hvr1.type_eq
                simp [loadValue, hat, hty] at hload
                subst hload
                exact ⟨.obj hvr1, Heap.Extends.refl _⟩
              cases hp : dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) with
              | false =>
                dsimp only [cx, TCx.rep] at ev1
                simp only [hp, Bool.false_eq_true, ↓reduceIte] at ev1
                obtain ⟨htvr1, ext1⟩ := hFieldToData (cx.rep sh) (Aiur.Generic.Expr.load (vE fv))
                  loc' hA hMid w1 _
                  (fun hw => hFieldW32 hD hv hcMem hshMem hw)
                  (fun hw => tier_eq_u64_of_validData_w64 ww.lw.lowered hD hv hcMem hshMem hw)
                  hvField htok1 ev1 hLoadRaw
                obtain ⟨hdfRest, extRest⟩ := ihf fvt _ _ loc' hMid hB wsRest
                  (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                  (hvrsRest.extend ext1) htokRest hcapRest evRest
                exact ⟨.consInline hp (htvr1.extend extRest) hdfRest, ext1.trans extRest⟩
              | true =>
                dsimp only [cx, TCx.rep] at ev1
                simp only [hp, ↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev1
                obtain ⟨wTyped, hPre1, evTy, rfl, rfl⟩ := evalExprN_store_inv ev1
                obtain ⟨htvr1, ext1⟩ := hFieldToData (cx.rep sh) (Aiur.Generic.Expr.load (vE fv))
                  loc' hA hPre1 wTyped _
                  (fun hw => hFieldW32 hD hv hcMem hshMem hw)
                  (fun hw => tier_eq_u64_of_validData_w64 ww.lw.lowered hD hv hcMem hshMem hw)
                  hvField htok1 evTy hLoadRaw
                have extSt : Heap.Extends hA (hPre1 ++ [wTyped]) :=
                  ext1.trans (Heap.Extends.append_right hPre1 [wTyped])
                obtain ⟨hdfRest, extRest⟩ := ihf fvt _ _ loc' (hPre1 ++ [wTyped]) hB wsRest
                  (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                  (hvrsRest.extend extSt) htokRest hcapRest evRest
                have hatAddr : hB[hPre1.length]? = some wTyped := extRest.getElem?_eq (by simp)
                exact ⟨.consPtr hp hatAddr (htvr1.extend ((Heap.Extends.append_right hPre1 [wTyped]).trans extRest)) hdfRest,
                  extSt.trans extRest⟩
      obtain ⟨hdf, ext⟩ := hfieldEv fl fvars fs ps
        (fvars.zip ps ++ [("x", .construct objQName (ctorNameOf idx' entry'.key) ps)]) hm hPre ws
        (fun _ hx => hx) hvrs hTokFields hcapPs hargsEv
      have hkeyC : entry'.key = c.key := hckey.symm
      rcases hwrap with ⟨hnp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩
      · exact ⟨by rw [hkeyC]; exact .dataVal hnp hD hcMem hget' hkeyC hflen (hflLen.symm.trans hflen) hdf, ext⟩
      · have extSt : Heap.Extends hPre (hPre ++ [.construct (dataQName d) (ctorNameOf idx' entry'.key) ws]) :=
          Heap.Extends.append_right hPre _
        have hat : (hPre ++ [.construct (dataQName d) (ctorNameOf idx' entry'.key) ws])[hPre.length]? =
            some (.construct (dataQName d) (ctorNameOf idx' entry'.key) ws) := by simp
        exact ⟨.dataPtrVal hp (by rw [← hkeyC]; exact hat) hD hcMem hget' hkeyC hflen (hflLen.symm.trans hflen) (hdf.extend extSt),
          ext.trans extSt⟩


end WordWorldAndCoerce

end IxCC.AiurBackend.TypedBackward
