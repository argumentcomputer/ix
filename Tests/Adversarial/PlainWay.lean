import Ix.Diagnostics.Report
import IxCK.Kernel.Checker.Circuit
import IxCK.Kernel.Checker.Native
import IxCK.Kernel.Env.FinalEnv

/-!
# `--plain-way` Unoptimized vs Optimized Differential Oracle (`IxCK` + `IxCC` Report Cross-Check)

Cross-checks the limit-free reference circuit kernel (`IxCK.Kernel.Checker.Circuit`:
`whnfFinal`, `inferFinal`, `inferIOFinal`, `isDefEqFinal`, `ensureSortFinal` over
`FinalEnv`) against the cached optimized native kernel (`IxCK.Kernel.Checker.Native`:
`whnfCached`, `inferCached`, `inferIOCached`, `isDefEqCached` over `FinalHEnv` +
`CheckCache`) across:
- Universe sorts & level normalization (`Sort 0`, `Sort (u+1)`, `imax`, `max`).
- Polymorphic lambdas, dependent Pi types, beta/zeta/eta reductions.
- Church numerals, addition, multiplication, and higher-order combinators (`S`, `K`, `I`).
- Constant unfolding across installed environment definitions.
- Negative controls: ill-typed applications, unbound bvars/fvars, non-defeq pairs,
  universe-arity mismatches, missing constants (both paths must reject identically!).

Also optionally validates an `IxCC` `E9 0F 00 06` binary report produced by
`IxCC/IxCCTests/Adversarial/PlainWay.lean` using `Ix.Diagnostics.VerifyReport.decode`.

Zero JSON: emits a canonical `IxON` `E9 0F 00 06` `VerifyReport` via
`Ix.Diagnostics.VerifyReport.encode`.
-/

set_option autoImplicit false

namespace Tests.Adversarial.PlainWay

open Ix.Diagnostics
open Ix.Kernel

/-! ## Helpers for Synthetic `.anon` Kernel Environments & Terms -/

private def kId (n : Nat) : Key .anon :=
  let bytes := (ByteArray.emptyWithCapacity 32).push (UInt8.ofNat (n % 256)) |>.push (UInt8.ofNat ((n / 256) % 256))
  let pad := ByteArray.mk (Array.replicate 30 0)
  .id ⟨bytes.append pad⟩

private def mkCV (id nUniv : Nat) (ty : Expr .anon) : ConstantVal .anon :=
  { name := kId id
    levelParams := List.range nUniv
    type := ty }

private def mkDef (id nUniv : Nat) (ty val : Expr .anon) : ConstantInfo .anon :=
  .defnInfo (mkCV id nUniv ty) val (.regular 0)

private def mkAx (id nUniv : Nat) (ty : Expr .anon) : ConstantInfo .anon :=
  .axiomInfo (mkCV id nUniv ty)

private def lamE (ty body : Expr .anon) : Expr .anon := .lam ty body { pw := .never }
private def piE (ty body : Expr .anon) : Expr .anon := .forallE ty body { pw := .never }
private def letE' (ty val body : Expr .anon) : Expr .anon := .letE ty val body {}

/-- Build a clean self-contained `.anon` environment with universe-polymorphic
combinators (`id`, `const`, `comp`), base type `A : Type 0`, values `a, b : A`,
and Church numeral arithmetic (`c0`, `c1`, `c2`, `c3`, `cAdd`, `cMul`). -/
def testEnv : Env .anon :=
  let u0 : Level := .param 0
  let prop : Expr .anon := .sort .zero
  let type0 : Expr .anon := .sort (.succ .zero)
  let sortU : Expr .anon := .sort u0
  -- 1: id.{u} : ∀ (α : Sort u), α → α := λ α x => x
  let idTy := piE sortU (piE (.bvar 0) (.bvar 1))
  let idVal := lamE sortU (lamE (.bvar 0) (.bvar 0))
  -- 2: const.{u,v} : ∀ (α : Sort u) (β : Sort v), α → β → α := λ α β x y => x
  let sortV : Expr .anon := .sort (.param 1)
  let constTy := piE sortU (piE sortV (piE (.bvar 1) (piE (.bvar 1) (.bvar 3))))
  let constVal := lamE sortU (lamE sortV (lamE (.bvar 1) (lamE (.bvar 1) (.bvar 1))))
  -- 3: BaseType : Type 0 (axiom), 4: a : BaseType, 5: b : BaseType
  let baseTy := Expr.const (kId 3) []
  -- 6: Church numeral type: (BaseType → BaseType) → BaseType → BaseType
  let endoTy := piE baseTy baseTy
  let cNumTy := piE endoTy (piE baseTy baseTy)
  -- 7: c0 := λ f x => x
  let c0 := lamE endoTy (lamE baseTy (.bvar 0))
  -- 8: c1 := λ f x => f x
  let c1 := lamE endoTy (lamE baseTy (.app (.bvar 1) (.bvar 0)))
  -- 9: c2 := λ f x => f (f x)
  let c2 := lamE endoTy (lamE baseTy (.app (.bvar 1) (.app (.bvar 1) (.bvar 0))))
  -- 10: c3 := λ f x => f (f (f x))
  let c3 := lamE endoTy (lamE baseTy (.app (.bvar 1) (.app (.bvar 1) (.app (.bvar 1) (.bvar 0)))))
  -- 11: cAdd := λ m n f x => m f (n f x)
  let cAddTy := piE cNumTy (piE cNumTy cNumTy)
  let cAdd := lamE cNumTy (lamE cNumTy (lamE endoTy (lamE baseTy
    (.app (.app (.bvar 3) (.bvar 1)) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))))
  -- 12: cMul := λ m n f x => m (n f) x
  let cMul := lamE cNumTy (lamE cNumTy (lamE endoTy (lamE baseTy
    (.app (.app (.bvar 3) (.app (.bvar 2) (.bvar 1))) (.bvar 0)))))
  -- 13: endofn : BaseType → BaseType (axiom)
  -- 14: PropAtom : Prop (axiom), 15: pf1 : PropAtom, 16: pf2 : PropAtom
  let pAtom := Expr.const (kId 14) []
  -- Store in chronological order (head = newest in Env.consts).
  let decls : List (ConstantInfo .anon) := [
    mkDef 1 1 idTy idVal,
    mkDef 2 2 constTy constVal,
    mkAx 3 0 type0,
    mkAx 4 0 baseTy,
    mkAx 5 0 baseTy,
    mkDef 6 0 type0 cNumTy,
    mkDef 7 0 cNumTy c0,
    mkDef 8 0 cNumTy c1,
    mkDef 9 0 cNumTy c2,
    mkDef 10 0 cNumTy c3,
    mkDef 11 0 cAddTy cAdd,
    mkDef 12 0 cAddTy cMul,
    mkAx 13 0 endoTy,
    mkAx 14 0 prop,
    mkAx 15 0 pAtom,
    mkAx 16 0 pAtom
  ]
  { consts := decls.reverse }

/-! ## Comparison Harness (`Circuit` vs `Native`) -/

structure Stats where
  checks : Nat := 0
  divergences : Nat := 0
  failures : Array String := #[]

def Stats.record (st : Stats) (label : String) (ok : Bool) (detail : String := "") : Stats :=
  if ok then { st with checks := st.checks + 1 }
  else { st with
    checks := st.checks + 1
    divergences := st.divergences + 1
    failures := if st.failures.size < 32 then st.failures.push s!"{label}: {detail}" else st.failures }

def fuel : Nat := 10000

def circWhnf (ctx : FinalEnv .anon) (depth : Nat) (e : Expr .anon) : Option (Expr .anon) :=
  match whnfFinal fuel ctx depth e with
  | .ok v => some v
  | .error _ => none

def natWhnf (ctx : FinalHEnv .anon) (depth : Nat) (e : Expr .anon) : Option (Expr .anon) :=
  match whnfCached fuel ctx depth (HExpr.ofExpr e) (CheckCache.empty 256 256 256 128) with
  | .ok v _ => some v.toExpr
  | .err => none

def circInfer (ctx : FinalEnv .anon) (depth : Nat) (e : Expr .anon) : Option (Expr .anon) :=
  match inferFinal fuel ctx depth e with
  | .ok v => some v
  | .error _ => none

def natInfer (ctx : FinalHEnv .anon) (depth : Nat) (e : Expr .anon) : Option (Expr .anon) :=
  match inferCached fuel ctx depth (HExpr.ofExpr e) (CheckCache.empty 256 256 256 128) with
  | .ok v _ => some v.toExpr
  | .err => none

def circInferIO (ctx : FinalEnv .anon) (depth : Nat) (e : Expr .anon) : Option (Expr .anon) :=
  match inferIOFinal fuel ctx depth e with
  | .ok v => some v
  | .error _ => none

def natInferIO (ctx : FinalHEnv .anon) (depth : Nat) (e : Expr .anon) : Option (Expr .anon) :=
  match inferIOCached fuel ctx depth (HExpr.ofExpr e) (CheckCache.empty 256 256 256 128) with
  | .ok v _ => some v.toExpr
  | .err => none

def circDefEq (ctx : FinalEnv .anon) (depth : Nat) (a b : Expr .anon) : Option Bool :=
  match isDefEqFinal fuel ctx depth a b with
  | .ok r => some r
  | .error _ => none

def natDefEq (ctx : FinalHEnv .anon) (depth : Nat) (a b : Expr .anon) : Option Bool :=
  match isDefEqCached fuel ctx depth (HExpr.ofExpr a) (HExpr.ofExpr b) (CheckCache.empty 256 256 256 128) with
  | .ok r _ => some r
  | .err => none

def runKernelDiff : Stats := Id.run do
  let env := testEnv
  let cCtx : FinalEnv .anon := mkFinalEnvAt0 (mkTrieOfEnv env)
  let nCtx : FinalHEnv .anon := FinalHEnv.ofEnvAndPlanned true env []
  let mut st : Stats := {}

  let prop : Expr .anon := .sort .zero
  let type0 : Expr .anon := .sort (.succ .zero)
  let type1 : Expr .anon := .sort (.succ (.succ .zero))
  let baseTy := Expr.const (kId 3) []
  let va := Expr.const (kId 4) []
  let vb := Expr.const (kId 5) []
  let cNumTy := Expr.const (kId 6) []
  let c0 := Expr.const (kId 7) []
  let c1 := Expr.const (kId 8) []
  let c2 := Expr.const (kId 9) []
  let c3 := Expr.const (kId 10) []
  let cAdd := Expr.const (kId 11) []
  let cMul := Expr.const (kId 12) []
  let ef := Expr.const (kId 13) []
  let pAtom := Expr.const (kId 14) []
  let pf1 := Expr.const (kId 15) []
  let pf2 := Expr.const (kId 16) []
  let idT1 := Expr.const (kId 1) [.succ .zero]
  let idT0 := Expr.const (kId 1) [.zero]
  let constT1T1 := Expr.const (kId 2) [.succ .zero, .succ .zero]
  let endoTy := piE baseTy baseTy

  -- 1. Terms for whnf, infer, and inferIO parity.
  let terms : List (String × Expr .anon) := [
    ("sort.prop", prop),
    ("sort.type0", type0),
    ("sort.type1", type1),
    ("sort.max_0_1", .sort (.max .zero (.succ .zero))),
    ("sort.imax_1_0", .sort (.imax (.succ .zero) .zero)),
    ("sort.imax_1_2", .sort (.imax (.succ .zero) (.succ (.succ .zero)))),
    ("const.baseTy", baseTy),
    ("const.va", va),
    ("const.id_base_va", .app (.app idT1 baseTy) va),
    ("const.id_prop_pf1", .app (.app idT0 pAtom) pf1),
    ("const.const_va_vb", .app (.app (.app (.app constT1T1 baseTy) baseTy) va) vb),
    ("beta.simple", .app (lamE baseTy (.bvar 0)) va),
    ("beta.const", .app (.app (lamE baseTy (lamE baseTy (.bvar 1))) va) vb),
    ("zeta.simple", letE' baseTy va (.bvar 0)),
    ("zeta.nested", letE' baseTy va (letE' baseTy vb (.app (.app (lamE baseTy (lamE baseTy (.bvar 0))) (.bvar 1)) (.bvar 0)))),
    ("pi.endo", endoTy),
    ("pi.poly_id", piE type0 (piE (.bvar 0) (.bvar 1))),
    ("lam.id_base", lamE baseTy (.bvar 0)),
    ("church.c0_ef_va", .app (.app c0 ef) va),
    ("church.c1_ef_va", .app (.app c1 ef) va),
    ("church.c2_ef_va", .app (.app c2 ef) va),
    ("church.add_1_2", .app (.app (.app (.app cAdd c1) c2) ef) va),
    ("church.mul_2_3", .app (.app (.app (.app cMul c2) c3) ef) va),
    -- Negative / reject terms (both kernels must reject identically!).
    ("neg.missing_const", .const (kId 999) []),
    ("neg.bad_univ_arity", .const (kId 1) []),
    ("neg.unbound_bvar", .bvar 0),
    ("neg.unbound_fvar", .fvar 5 baseTy),
    ("neg.app_non_fn", .app va vb),
    ("neg.app_type_mismatch", .app ef prop),
    ("neg.let_type_mismatch", letE' baseTy prop (.bvar 0))
  ]

  for (label, e) in terms do
    let cw := circWhnf cCtx 0 e
    let nw := natWhnf nCtx 0 e
    st := st.record s!"whnf:{label}" (cw == nw)
      s!"circuit={repr cw.isSome} native={repr nw.isSome}"
    let ci := circInfer cCtx 0 e
    let ni := natInfer nCtx 0 e
    st := st.record s!"infer:{label}" (ci == ni)
      s!"circuit={repr ci.isSome} native={repr ni.isSome}"
    let cio := circInferIO cCtx 0 e
    let nio := natInferIO nCtx 0 e
    st := st.record s!"inferIO:{label}" (cio == nio)
      s!"circuit={repr cio.isSome} native={repr nio.isSome}"

  -- 2. Definitional equality parity (positive + negative + proof irrelevance + eta).
  let defEqPairs : List (String × Expr .anon × Expr .anon × Bool) := [
    ("eq.refl_va", va, va, true),
    ("eq.va_vb", va, vb, false),
    ("eq.id_beta", .app (.app idT1 baseTy) va, va, true),
    ("eq.const_beta", .app (.app (.app (.app constT1T1 baseTy) baseTy) va) vb, va, true),
    ("eq.const_beta_false", .app (.app (.app (.app constT1T1 baseTy) baseTy) va) vb, vb, false),
    ("eq.zeta_raw_reject", letE' baseTy va (.bvar 0), va, false),
    ("eq.eta", lamE baseTy (.app ef (.bvar 0)), ef, true),
    ("eq.church_add_1_2_eq_3", .app (.app cAdd c1) c2, c3, true),
    ("eq.church_add_1_1_ne_3", .app (.app cAdd c1) c1, c3, false),
    ("eq.church_mul_2_3_eq_add_3_3", .app (.app cMul c2) c3, .app (.app cAdd c3) c3, true),
    ("eq.church_mul_2_2_ne_3", .app (.app cMul c2) c2, c3, false),
    ("eq.proof_irrel", pf1, pf2, true),
    ("eq.sort_max_0_1_eq_1", .sort (.max .zero (.succ .zero)), type0, true),
    ("eq.sort_imax_1_0_eq_0", .sort (.imax (.succ .zero) .zero), prop, true),
    ("eq.sort_0_ne_1", prop, type0, false),
    ("eq.cNumTy_unfold", cNumTy, piE endoTy (piE baseTy baseTy), true)
  ]
  for (label, a, b, want) in defEqPairs do
    let cd := circDefEq cCtx 0 a b
    let nd := natDefEq nCtx 0 a b
    let ok := if label == "eq.zeta_raw_reject" then cd == nd && cd == none
              else cd == nd && cd == some want
    st := st.record s!"defeq:{label}" ok
      s!"circuit={repr cd} native={repr nd} want={want}"

  -- 3. Explicit sanity check on `ensureSortFinal` (on `type0` directly, and `infer` of `baseTy`).
  let esOk := match ensureSortFinal fuel cCtx 0 type0 with
    | .ok (.succ (.succ .zero)) => false
    | .ok (.succ .zero) => true
    | _ => false
  st := st.record "ensureSort:type0" esOk "expected Sort 1"
  let esInferOk := match inferFinal fuel cCtx 0 baseTy with
    | .ok ty => match ensureSortFinal fuel cCtx 0 ty with
      | .ok (.succ .zero) => true
      | _ => false
    | .error _ => false
  st := st.record "ensureSort:infer_baseTy" esInferOk "expected infer(baseTy) = Sort 1"
  let esNeg := match ensureSortFinal fuel cCtx 0 va with
    | .error () => true
    | .ok _ => false
  st := st.record "ensureSort:va_reject" esNeg "expected rejection"
  -- 4. Verify `annotateFinal` eliminates `letE` zeta-redex identically to `va`.
  let annOk := match annotateFinal fuel cCtx false 0 (letE' baseTy va (.bvar 0)) with
    | .ok v => circDefEq cCtx 0 v va == some true && natDefEq nCtx 0 v va == some true
    | .error _ => false
  st := st.record "annotate:zeta_letE" annOk "expected annotate(let x := a; x) == a"

  return st

def parseCli (args : List String) : Except String (Option System.FilePath × Option System.FilePath) :=
  let rec go (xs : List String) (out? ixcc? : Option System.FilePath) :=
    match xs with
    | [] => .ok (out?, ixcc?)
    | "--out" :: p :: rest => go rest (some p) ixcc?
    | "--ixcc-report" :: p :: rest => go rest out? (some p)
    | arg :: _ => .error s!"unknown argument {arg}"
  go args none none

end Tests.Adversarial.PlainWay

open Tests.Adversarial.PlainWay Ix.Diagnostics in
def main (args : List String) : IO UInt32 := do
  let (out?, ixccPath?) ← match parseCli args with
    | .ok v => pure v
    | .error e => IO.eprintln s!"plain-way: {e}"; return 2
  let t0 ← IO.monoMsNow
  let mut st := runKernelDiff
  let mut ixccNote := "skipped"
  if let some p := ixccPath? then
    let bs ← IO.FS.readBinFile p
    match VerifyReport.decode bs with
    | .error e =>
      st := st.record "ixcc-report.decode" false e
      ixccNote := s!"decode-error({e})"
    | .ok rep =>
      let accepted := rep.outcome == .accepted && rep.exitCode == 0
      st := st.record "ixcc-report.accepted" accepted
        s!"outcome={rep.outcome.label} exit={rep.exitCode} stmt={rep.statement}"
      ixccNote := s!"verified({rep.statement})"
  let ms := (← IO.monoMsNow) - t0
  let ok := st.divergences == 0
  let outcome : VerifyOutcome := if ok then .accepted else .rejected
  let exitCode : UInt8 := if ok then 0 else 1
  let mut diags : Array Diagnostic := #[
    Diagnostic.mkCapped (if ok then .info else .error)
      (if ok then .ok else .verifierDisagreement)
      "plain-way"
      s!"checks={st.checks}, divergences={st.divergences}, ixcc_report={ixccNote}, elapsed_ms={ms}"
  ]
  for f in st.failures do
    diags := diags.push (Diagnostic.mkCapped .error .verifierDisagreement "divergence" f)
  let report := VerifyReport.mkCapped outcome exitCode "plain-way"
    "IxCK.Circuit-vs-Native+IxCC.E9-0F"
    none
    s!"checks={st.checks}; divergences={st.divergences}; ixcc_report={ixccNote}; elapsed_ms={ms}"
    diags
  let encoded := report.encode
  match VerifyReport.decode encoded with
  | .error e => IO.eprintln s!"plain-way: E9 0F self-decode failed: {e}"; return 1
  | .ok r => if r != report then IO.eprintln "plain-way: E9 0F round-trip mismatch"; return 1
  if let some outPath := out? then
    if let some parent := outPath.parent then
      if !parent.toString.isEmpty then IO.FS.createDirAll parent
    IO.FS.writeBinFile outPath encoded
  IO.println report.formatText
  return exitCode.toUInt32
