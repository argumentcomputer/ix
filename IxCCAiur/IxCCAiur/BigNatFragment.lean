import IxCC.Src.Hints
import IxCC.Src.Pinned
import IxCCAiur.BigNatLower
import IxCCAiur.TypedBackwardCore

/-! # Executable fragment accepted by whole-program BigNat backward simulation -/

namespace IxCC.AiurBackend.BigNatWholeProof
open Fir (Program Code Alt Rhs)
open Lam (Prim)
open Fir.Shape (ShapeCert FunShapes)
open IxCC.Shape (Shape DataDecl)
open IxCC.Key
open TypedRep
open TypedBackward (isNatCoreRep paramsNodup natPinsDistinct noWordPrims noNatBoundNarrowing)
open Lower (allDistinct ctorEntry? natLimit)
open BigNatLower
/-- Every constructor key in each `DataDecl` of `cert` appears at most once. -/
def dataCtorsNodup (cert : ShapeCert) : Bool :=
  cert.datas.all fun D => allDistinct (D.ctors.map Prod.fst)

/-- Primitives accepted by `bigCoreProgram`: all 16 `Nat` primitives plus `UInt8.{ofNat,toNat,land,lor,xor}`. -/
def bigAllowedPrim : Prim → Bool
  | .word .w8 .ofNat | .word .w8 .toNat | .word .w8 .land | .word .w8 .lor | .word .w8 .xor => true
  | .word _ _ => false
  | .arr _ => false
  | _ => true

/-- Right-hand side check: allowed primitive (with `< 2^56` literal operands in `UInt8.{land,lor,xor}`
when lowered through `TypedLower`) and `fast.ctorEntry?` matching `Lower.ctorEntry?`. -/
def bigAllowedRhs (P : Program) (fast : FastRepEnv) : Rhs → Bool
  | .prim (.word .w8 .land) as | .prim (.word .w8 .lor) as | .prim (.word .w8 .xor) as =>
    as.all fun a => match a with | .lit (.nat n) => decide (n < natLimit) | _ => true
  | .prim op _ => bigAllowedPrim op
  | .ctor c _ => fast.ctorEntry? P c.key == ctorEntry? P c.key
  | .proj _ c _ => fast.ctorEntry? P c == ctorEntry? P c
  | .arg _ | .call _ _ => true

mutual

def codeBigOk (P : Program) (cert : ShapeCert) (feat : Features) (fast : FastRepEnv)
    (fsh : FunShapes) : Code → Bool
  | .bind x r k =>
    bigAllowedRhs P fast r &&
    (fast.repOf (fsh.var x) == repOf P cert feat (fsh.var x)) &&
    isNatCoreRep (repOf P cert feat (fsh.var x)) &&
    codeBigOk P cert feat fast fsh k
  | .jp _ ps _ b k =>
    ps.all (fun p =>
      (fast.repOf (fsh.var p) == repOf P cert feat (fsh.var p)) &&
      isNatCoreRep (repOf P cert feat (fsh.var p))) &&
    codeBigOk P cert feat fast fsh b &&
    codeBigOk P cert feat fast fsh k
  | .case _ alts d =>
    altsBigOk P cert feat fast fsh alts &&
    optBigOk P cert feat fast fsh d
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true

def altsBigOk (P : Program) (cert : ShapeCert) (feat : Features) (fast : FastRepEnv)
    (fsh : FunShapes) : List Alt → Bool
  | [] => true
  | .mk k b :: rest =>
    (fast.ctorEntry? P k == ctorEntry? P k) &&
    codeBigOk P cert feat fast fsh b &&
    altsBigOk P cert feat fast fsh rest

def optBigOk (P : Program) (cert : ShapeCert) (feat : Features) (fast : FastRepEnv)
    (fsh : FunShapes) : Option Code → Bool
  | none => true
  | some c => codeBigOk P cert feat fast fsh c

end

/-- Decidable check verifying that `fast := buildFastRepEnv P cert feat` agrees with
`(P, cert, feat)` on `datasArr`, `validDataArr`, `ctorEntry?` across all data/enum keys,
and `repOf` across all data fields. -/
def fastRepEnvOk (P : Program) (cert : ShapeCert) (feat : Features) (fast : FastRepEnv) : Bool :=
  (fast.datasArr.size == cert.datas.length) &&
  ((List.range cert.datas.length).all fun d =>
    (fast.validDataArr.getD d false == validData P cert d) &&
    match fast.datasArr[d]?, cert.data? d with
    | some D1, some D2 => D1.ctors == D2.ctors
    | none, none => true
    | _, _ => false) &&
  (fast.validDataArr.size == cert.datas.length) &&
  (cert.datas.all fun D =>
    D.ctors.all fun (k, fl) =>
      (fast.ctorEntry? P k == ctorEntry? P k) &&
      fl.all fun sh =>
        (fast.repOf sh == repOf P cert feat sh) &&
        isNatCoreRep (repOf P cert feat sh)) &&
  (cert.enums.all fun (_, ks) =>
    ks.all fun k => fast.ctorEntry? P k == ctorEntry? P k) &&
  dataCtorsNodup cert

/-- Decidable check (used only on the empty-plan fast path) verifying `fast` matches
`TypedRep.dataIsPtr`/`dataFieldNeedsPtr` and `plan` marks no data fields, vars, or rets. -/
def fastPtrMatch (P : Program) (cert : ShapeCert) (feat : Features)
    (plan : BigNatPlan) (fast : FastRepEnv) : Bool :=
  ((List.range cert.datas.length).all fun d =>
    fast.isPtrData d == dataIsPtr P cert feat d) &&
  (cert.datas.zipIdx.all fun (D, d) =>
    D.ctors.zipIdx.all fun ((_, fl), ci) =>
      fl.zipIdx.all fun (sh, fi) =>
        !plan.isBigDataField d ci fi &&
        fast.dataFieldNeedsPtr d (fast.repOf sh) == dataFieldNeedsPtr P cert feat d (repOf P cert feat sh)) &&
  (P.funList.all fun (f, fd) =>
    !plan.isBigRet f &&
    fd.params.all fun (p, _) => !plan.isBigVar f p)

/-- Decidable fragment predicate for whole-program `BigNat` backward soundness (function-level;
intentionally omits `exportParamsOk` so non-`Nat` parameter roots are covered directly). -/
def bigCoreProgram (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  let feat := scanFeatures P
  let fast := buildFastRepEnv P cert feat
  (Fir.Shape.check P cert && noNatBoundNarrowing P cert) &&
  paramsNodup P &&
  natPinsDistinct P &&
  !feat.usesW32 &&
  fastRepEnvOk P cert feat fast &&
  (P.funList.all fun (f, fd) =>
    let fsh := cert.fn f
    (fd.params.all fun (p, _) =>
      (fast.repOf (fsh.var p) == repOf P cert feat (fsh.var p)) &&
      isNatCoreRep (repOf P cert feat (fsh.var p))) &&
    (fast.repOf fsh.ret == repOf P cert feat fsh.ret) &&
    isNatCoreRep (repOf P cert feat fsh.ret) &&
    codeBigOk P cert feat fast fsh fd.body) &&
  (!plan.isEmpty || (noWordPrims P && fastPtrMatch P cert feat plan fast))


/-- A requested fragment certificate fails if any inferred shape or instruction is unsupported. -/
def requireFragment (requested : Bool) (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Except String Unit :=
  if requested && !bigCoreProgram P cert plan then
    .error "the lowered FIR does not satisfy the whole-program BigNat proof fragment"
  else .ok ()

theorem bigCoreProgram_of_requireFragment {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (ok : requireFragment true P cert plan = .ok ()) : bigCoreProgram P cert plan = true := by
  cases h : bigCoreProgram P cert plan <;> simp_all [requireFragment]

end IxCC.AiurBackend.BigNatWholeProof

namespace IxCC.AiurBackend.Driver

/-- Retain only `.word` proposals inside the `BigNatWholeProof.bigAllowedPrim` `UInt8` fragment
(`ofNat`, `toNat`, `land`, `lor`, `xor`) and drop `.array`/`.limb`/`.guess` proposals, preserving
`.eqn`/`.csimp`/`.lazy`/`.inline`/`.case` proposals unchanged. Non-`w8` word ops
(`UInt32`/`UInt64`, e.g. inside `Blake3.Pure.hash`) therefore compile from their pure Lean
`Nat` kernel bodies so `(TypedRep.scanFeatures P).usesW32 = false` and `bigCoreProgram = true`,
while `blake3.hash_words` binds `blake3PureWords` to the verified `Blake3` chip. Other words use
ordinary kernel definitions; source reachability uses the full hint set. -/
def filterCertifiedProposals (pins : Src.Pins) (proposals : Array Src.Proposal) :
    Array Src.Proposal :=
  proposals.filter fun pr =>
    match pr.kind with
    | .word =>
      match Src.Pinned.wordAt? pins pr.subject with
      | some (.w8, .ofNat) | some (.w8, .toNat)
      | some (.w8, .land) | some (.w8, .lor) | some (.w8, .xor) => true
      | _ => false
    | .array | .limb | .guess => false
    | _ => true

end IxCC.AiurBackend.Driver
