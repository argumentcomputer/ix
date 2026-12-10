import IxCC.Own.Plain.Certificate
import IxCC.Own.Plain.Sink
import IxCC.Own.Plain.FirOpt
import IxCC.Cfg.Rc.Public
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.Auto
import IxCC.Cfg.Rc.Scoped
import IxCC.Recheck.Run

set_option autoImplicit false

namespace IxCC.Own.Plain

open IxCC.Ixon

/-- Parameter ownership/locality mode derived from Ixon v5 `BinderMode`
(borrowed -> `.borrow`, unique -> `.unique`, otherwise `.shared`). -/
inductive ParamMode where
  | shared
  | borrow
  | unique
  deriving DecidableEq, Repr, Inhabited

/-- Map an Ixon v5 `BinderMode` to its `ParamMode`. -/
def ParamMode.ofBinderMode (c : V3.BinderMode) : ParamMode :=
  if c.isBorrowed then .borrow
  else if c.isUnique then .unique
  else .shared

/-- Map an Ixon v5 `BinderMode` to an `Own.PSig`. -/
def PSig.ofBinderMode (c : V3.BinderMode) (rep : Fir.Rep := .tobj) : Own.PSig :=
  match ParamMode.ofBinderMode c with
  | .borrow =>
    { mode := .borrowed false
      kind := if c.isUnique then .unique true else .shared
      rep }
  | .unique => { mode := .owned, kind := .unique true, rep }
  | .shared => Own.PSig.plain rep

/-- Prefer `primary` when it carries a non-default binder mode;
otherwise fall back to `fallback`. -/
def mergeBinderMode (primary fallback : V3.BinderMode) : V3.BinderMode :=
  if !primary.isDefault then primary else fallback

/-- Binder modes for source constant `c` combining its resolved equation body,
declaration value, and Π-type telescope. -/
def srcConstContracts (src : Src.Program) (c : Src.CId) : List V3.BinderMode :=
  let piContracts : List V3.BinderMode :=
    match src.decl? c with
    | some d => d.type.pis.1.map (·.1.mode.input)
    | none => []
  let valContracts : List V3.BinderMode :=
    match src.decl? c with
    | some (.defn _ _ _ _ v) => v.lams.1.map (·.1.mode.input)
    | _ => []
  let eqContracts : List V3.BinderMode :=
    match src.table.resolveOf c with
    | some (.eqn _ body) => body.lams.1.map (·.1.mode.input)
    | _ => []
  let arity := max (max piContracts.length valContracts.length) eqContracts.length
  (List.range arity).map fun i =>
    mergeBinderMode (eqContracts.getD i .many)
      (mergeBinderMode (valContracts.getD i .many) (piContracts.getD i .many))

mutual
/-- Extract hole indices and inherited binder modes from a specialisation
`Key.ArgKey` (including holes nested inside `.con` trees). -/
def argKeyHoles (c : V3.BinderMode) : Key.ArgKey → List (Nat × V3.BinderMode)
  | .hole h => [(h, c)]
  | .con _ ks => argKeyHolesList c ks
  | .glob _ | .lit _ => []

def argKeyHolesList (c : V3.BinderMode) : List Key.ArgKey → List (Nat × V3.BinderMode)
  | [] => []
  | k :: ks => argKeyHoles c k ++ argKeyHolesList c ks
end

/-- Binder modes traced from `src` through `Key.GKey` (including P4 specialisations
and P5 workers). -/
def srcKeyContracts (src : Src.Program) : Key.GKey → List V3.BinderMode
  | .const c _ | .byName c _ | .recStar c _ => srcConstContracts src c
  | .wrapper h _ =>
    match h with
    | .ctor c | .quotMk c | .quotLift c | .recr c | .cases c => srcConstContracts src c
    | .prim _ => []
    | .word .. => []
    | .array _ | .limb _ => []
  | .spec g args =>
    let base := srcKeyContracts src g
    let holeContracts : List (Nat × V3.BinderMode) :=
      (args.zipIdx).foldl (fun acc (arg, i) =>
        acc ++ argKeyHoles (base.getD i .many) arg) []
    let numHoles := holeContracts.foldl (fun m (h, _) => max m (h + 1)) 0
    (List.range numHoles).map fun h => (holeContracts.lookup h).getD .many
  | .worker g keep =>
    let base := srcKeyContracts src g
    ((List.range keep.length).zip keep).filterMap fun (i, k) =>
      if k then some (base.getD i .many) else none
  | .lam _ _ | .dispatch _ | .entry _ _ => []

/-- Result mode traced from `src` through `Key.GKey`. Lifted lambdas (`.lam`) do not
inherit their enclosing parent's `@unique` return mode. -/
def srcKeyResult (src : Src.Program) : Key.GKey → V3.ResultMode
  | .const c _ | .byName c _ =>
    ((src.decl? c).map (Lam.Erase.lastRes ·.type)).getD .shared
  | .spec g _ | .worker g _ => srcKeyResult src g
  | _ => .shared

/-- Binder modes traced from `src` and any parent function already present
in `P` through `Key.GKey` (including `.spec` and `.worker`). -/
def progKeyContracts (src : Src.Program) (P : Fir.Program) : Key.GKey → List V3.BinderMode
  | .spec g args =>
    let base := progKeyContracts src P g
    let holeContracts : List (Nat × V3.BinderMode) :=
      (args.zipIdx).foldl (fun acc (arg, i) =>
        acc ++ argKeyHoles (base.getD i .many) arg) []
    let numHoles := holeContracts.foldl (fun m (h, _) => max m (h + 1)) 0
    (List.range numHoles).map fun h => (holeContracts.lookup h).getD .many
  | .worker g keep =>
    let base := progKeyContracts src P g
    ((List.range keep.length).zip keep).filterMap fun (i, k) =>
      if k then some (base.getD i .many) else none
  | k =>
    let fromSrc := srcKeyContracts src k
    match P.funList.find? (fun (_, fd) => decide (fd.key = k)) with
    | none => fromSrc
    | some (_, fd) =>
      let n := max fd.contracts.length fromSrc.length
      (List.range n).map fun i =>
        mergeBinderMode (fd.contracts.getD i .many) (fromSrc.getD i .many)

/-- Result mode traced from `src` and any parent function in `P`. Lifted lambdas (`.lam`)
keep only their own written return mode rather than inheriting their parent's `@unique`. -/
def progKeyResult (src : Src.Program) (P : Fir.Program) : Key.GKey → V3.ResultMode
  | .spec g _ | .worker g _ => progKeyResult src P g
  | k =>
    let fromSrc := srcKeyResult src k
    if !fromSrc.isDefault then fromSrc
    else
      match P.funList.find? (fun (_, fd) => decide (fd.key = k)) with
      | some (_, fd) => fd.result
      | none => .shared

/-- Enrich a `Fir.Fun` with any binder and result modes present on `src`. -/
def enrichFunContracts (src : Src.Program) (f : Fir.Fun) : Fir.Fun :=
  let fromSrc := srcKeyContracts src f.key
  let n := f.params.length
  let contracts := (List.range n).map fun i =>
    mergeBinderMode (f.contracts.getD i .many) (fromSrc.getD i .many)
  let result := if !f.result.isDefault then f.result else srcKeyResult src f.key
  { f with contracts, result }

/-- **The list form** (the specification of `enrichFirContracts`, which runs the linear
form below and is proved equal to this, `enrichFirContracts_eq_list`): enrich all functions
in `P` with source-level and parent-propagated binder and result modes from `src` and
`P`. Each function's key is looked up by `progKeyContracts`/`progKeyResult`, which rebuild
and search `P.funList`, and its modes are merged index by index (`getD`). -/
def enrichFirContractsList (src : Src.Program) (P : Fir.Program) : Fir.Program :=
  { P with
    funs := P.funs.map fun f =>
      let fromProg := progKeyContracts src P f.key
      let n := f.params.length
      let contracts := (List.range n).map fun i =>
        mergeBinderMode (f.contracts.getD i .many) (fromProg.getD i .many)
      let result := if !f.result.isDefault then f.result else progKeyResult src P f.key
      { f with contracts, result } }

/-- Whether `P` or any function key of `P` in `src` carries a written `@borrowed` or
`@unique` parameter/result contract (`O(P.size)` scan, kernel-evaluable style with zero
`HashMap`). -/
def hasWrittenContracts (src : Src.Program) (P : Fir.Program) : Bool :=
  (List.range P.size).any fun f =>
    match P.fun? f with
    | none => false
    | some fd =>
      fd.result.isUnique ||
      fd.contracts.any (fun c => c.isBorrowed || c.isUnique) ||
      (srcKeyResult src fd.key).isUnique ||
      (srcKeyContracts src fd.key).any (fun c => c.isBorrowed || c.isUnique)

/-- Kernel-evaluable enrichment of `P` with written `@borrowed`/`@unique` contracts from `src`:
returns `P` immediately in `O(P.size)` when neither `P` nor `src` carries written contracts,
otherwise runs `enrichFirContractsList src P` (zero `Std.HashMap`). -/
def enrichWrittenContracts (src : Src.Program) (P : Fir.Program) : Fir.Program :=
  if hasWrittenContracts src P then enrichFirContractsList src P else P

/-- Restore pre-`plainLowerFir` written parameter/result modes from `anf` onto `P`
(matching each function ID `f` whose key and parameter count match `anf.global? f`),
so written `@borrowed`/`@unique` parameter contracts on lifted `.lam` functions survive
`FirOpt.run` (`plainLowerFir`) at recheck/verify time. Kernel-evaluable (zero `HashMap`). -/
def restoreAnfContracts (anf : Anf.Program) (P : Fir.Program) : Fir.Program :=
  { P with
    funs := Src.NatMap.ofList (P.funList.map fun (f, fd) =>
      match anf.global? f with
      | some gd =>
        if decide (gd.key = fd.key) && gd.ps.length == fd.params.length then
          let n := fd.params.length
          let contracts := (List.range n).map fun i =>
            mergeBinderMode (fd.contracts.getD i .many) (gd.ps.getD i .many)
          let result := if !fd.result.isDefault then fd.result else gd.result
          (f, { fd with contracts, result })
        else (f, fd)
      | none => (f, fd)) }

/-- Whether `anf` carries any written `@borrowed` or `@unique` parameter/result contract
on any global (including lifted `.lam` functions). -/
def anfHasWrittenContracts (anf : Anf.Program) : Bool :=
  (List.range anf.size).any fun g =>
    match anf.global? g with
    | none => false
    | some gd =>
      gd.result.isUnique || gd.ps.any (fun c => c.isBorrowed || c.isUnique)

/-- Kernel-evaluable enrichment of `P` with written `@borrowed`/`@unique` contracts from
both `anf` (preserving lifted `.lam` written parameter contracts stripped by `FirOpt.run`)
and `src`: returns `P` immediately when neither `P`, `anf`, nor `src` carries written
contracts (zero `Std.HashMap`). -/
def enrichWrittenContractsFrom (src : Src.Program) (anf : Anf.Program) (P : Fir.Program) :
    Fir.Program :=
  if anfHasWrittenContracts anf then
    enrichFirContractsList src (restoreAnfContracts anf P)
  else
    enrichWrittenContracts src P

end IxCC.Own.Plain

namespace IxCC.Recheck.RcReplay
open Lean (Json)

structure Cert where
  base : Recheck.Cert
  own : Own.Plain.Certificate.Proposal

/-- The typed ownership certificate of a producer's JSON proposal, refused as admission refuses. -/
def ownProposal (ownJson : Json) : Except Err Own.Plain.Certificate.Proposal :=
  (Own.Plain.Certificate.Proposal.ofJson ownJson).mapError fun message =>
    { stage := .cert, code := "own.plain", message }

def Cert.toText (c : Cert) : String :=
  (Json.arr #[.str "ixcc/rc-cert/2", CertJson.cert c.base, c.own.toJson]).compress

def Cert.ofText (text : String) : Except String Cert := do
  CertJson.checkJsonText text
  let json ← Json.parse text
  match (← json.getArr?).toList with
  | [.str "ixcc/rc-cert/2", base, own] => return { base := ← CertJson.cert? base, own := ← Own.Plain.Certificate.Proposal.ofJson own }
  | _ => throw "rc.cert: unsupported certificate envelope"

/-- `Cert.ofText` with its refusal as the verifier reports it (`cert: cert.parse: …`): the reader
of `ixcc check-cert` and `compile --cert` for a plain-RC certificate. -/
def Cert.parse (text : String) : Except Err Cert :=
  (Cert.ofText text).mapError fun message => { stage := .cert, code := "cert.parse", message }

/-- The certificate's file: its text and a newline, the bytes `ixcc compile --emit-cert` writes. -/
def Cert.toFile (c : Cert) : String := c.toText ++ "\n"

/-- A plain-RC certificate as the verifier reads it: a file text and what `Cert.parse` reads it
as. -/
structure Cert.Read where
  text : String
  cert : Cert
  read : Cert.parse text = .ok cert

/-- **The producer's read-back** (`Recheck.Cert.readBack` for the plain-RC envelope): the
certificate's file text read back through `Cert.parse`, with every text and decode limit. -/
def Cert.readBack (c : Cert) : Except Err Cert.Read :=
  let text := c.toFile
  match h : Cert.parse text with
  | .ok d => .ok ⟨text, d, h⟩
  | .error e => .error e

structure Front where
  src : Src.Program
  checked : Src.Relevance.Checked
  lam : Lam.Program
  anf : Anf.Program
  fir : Fir.Program
  own : Own.Plain.Program
  cfg : Cfg.Rc.Program
  lowered : Rt.Lowered
  drop : Lir.FunId

def Front.reps (f : Front) : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
  (⟨f.lowered, f.drop⟩ : Cfg.Rc.Public.Lowered).reps

def Front.layout (f : Front) : Cfg.Rc.Native.Layout :=
  ⟨f.cfg.base.size, f.cfg.base.ctors.filter (fun c => c.arity > 0)⟩

def Front.env (f : Front) (base : Xv.Xl.Env) : Xv.Xl.Env :=
  f.layout.env base

/-- The inputs the end-to-end theorems about a front half made under
certificate `c` cover (`Recheck.Covered`, of `c.base`). -/
def Front.Covered (f : Front) (c : Cert) : Nat × List Nat → Prop :=
  Recheck.Covered c.base.mid f.src f.lam f.anf

def runFront (cfg : Config) (P : Src.Program) (c : Cert) : Except Err Front := do
  let (src, checked) ← Recheck.front cfg P c.base
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let anf ← Recheck.anfOf c.base src lam
  let rawFir ← (Fir.lower anf).mapError Err.ofFir
  let fir := Own.Plain.FirOpt.run rawFir
  let own ← (Own.Plain.Certificate.admit fir c.own).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate fir own.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := Cfg.Rc.Raw.withLayout fir candidate₀
  unless Cfg.Rc.checkScopedProgramAuto fir own.bodies candidate own.borrows own.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  let lowered ← (Cfg.Rc.Public.lowerAuto { names := cfg.names } fir own.bodies candidate own.borrows own.uniqs).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  return {
    src, checked, lam, anf, fir, own, cfg := candidate
    lowered := lowered.runtime, drop := lowered.drop }

/-- Existing backend validators with the single additional raw-word export
representation. A returned pointer must never be tagged as a Nat argument. -/
def backTyped (cfg : Config) (f : Front) (root : Ixon.Address) (c : Recheck.Cert) :
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) := do
  let rcEnv := f.env (Recheck.replayEnv cfg c)
  let xv ← (Xv.Select.select f.lowered.program).mapError Err.ofSelect
  (Xv.Validate.program rcEnv xv c.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv c.alloc).mapError fun message =>
    { stage := .alloc, code := "alloc.apply", message }
  let backendCfg := { Recheck.backendConfig cfg f.lowered root c with reps := f.reps, env := rcEnv }
  let (stacked, program, exports) ← (Backend.lay xl backendCfg).mapError Err.ofBackend
  return (xv, xl, stacked, program, exports)

structure Artifact where
  front : Front
  backend : Backend.Artifact
  roots : List Root

/-- Use the existing allocation, frame, ordering, typed-x86, encoding and ELF
validators directly, with every decision from the serialized certificate. -/
def run (cfg : Config) (P : Src.Program) (c : Cert) : Except Err Artifact := do
  let f ← runFront cfg P c
  let root := (f.src.roots.head?.map (·.1)).getD default
  let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
  let cfg := { cfg with provenance := some provenance }
  let (_, xl, stacked, program, exports) ← backTyped cfg f root c.base
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports provenance).mapError Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  return { front := f, backend, roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows }

/-! ## Certified RC Array & Unified Replay

Extends the plain-RC replay with array-aware dispatch (`Cfg.Rc.Public.lowerUnified`):
* Array-free programs execute the exact unchanged `Cfg.Rc.Public.lower` + `Layout.env` path
  (100% byte-identical);
* Array-using programs lower through `Cfg.Rc.ArrayPublic.lower` (verified static `ElemKind` +
  width-parametric raw scalar registers via `Cfg.Rc.ArrayNative.verifiedArrLayout` and
  `Rt.LowerRaw`, unified `Gen.decArr`, static boxed/packed array runtime procedures, and tight
  per-procedure clobbers `layout.arrEnv`). -/

/-- Certificate for direct FIR-level certified RC compilation (including array primitives). -/
structure ArrFirCert where
  own : Own.Plain.Certificate.Proposal
  alloc : List Xv.Alloc.Output
  frames : List Xv.Stacking.FrameLayout
  order : X86.Layout.Order

/-- Checked front-half artifact for FIR-level certified RC compilation. -/
structure ArrFirFront where
  fir : Fir.Program
  own : Own.Plain.Program
  cfg : Cfg.Rc.Program
  lowered : Rt.Lowered
  drop : Lir.FunId

def ArrFirFront.reps (f : ArrFirFront) : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
  (⟨f.lowered, f.drop⟩ : Cfg.Rc.Public.Lowered).reps

def ArrFirFront.layout (f : ArrFirFront) : Cfg.Rc.Native.Layout :=
  ⟨f.cfg.base.size, f.cfg.base.ctors.filter (fun c => c.arity > 0)⟩

/-- On the array route, `Gen.decArr` and the boxed array runtime procedures use the tight
per-procedure clobber environment `layout.arrEnv base`; array-free programs retain `layout.env base`. -/
def ArrFirFront.env (f : ArrFirFront) (base : Xv.Xl.Env) : Xv.Xl.Env :=
  if f.fir.hasArrPrim then f.layout.arrEnv base else f.layout.env base

/-- Checked end-to-end artifact for FIR-level certified RC compilation. -/
structure ArrFirArtifact where
  front : ArrFirFront
  xv : Xv.VProgram
  xl : Xv.LProgram
  stacked : Xv.Stacking.Stacked
  program : X86.Program
  exports : List (String × X86.BlockId)
  backend : Backend.Artifact

/-- Front-half replay starting from `Fir.Program` with unified array/array-free dispatch. -/
def runArrFirFront (cfg : Config) (fir : Fir.Program) (own : Own.Plain.Certificate.Proposal)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err ArrFirFront := do
  let own ← (Own.Plain.Certificate.admit fir own).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate fir own.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := if fir.hasArrPrim then candidate₀ else Cfg.Rc.Raw.withLayout fir candidate₀
  unless Cfg.Rc.checkScopedProgramAuto fir own.bodies candidate own.borrows own.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  let lowered ← (Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names } fir own.bodies candidate own.borrows own.uniqs ll).mapError
    fun message => { stage := .rt, code := "rc.lower", message }
  return { fir, own, cfg := candidate, lowered := lowered.runtime, drop := lowered.drop }

/-- Full FIR-level certified RC replay through selection, allocation validation, stacking,
layout, encoding, and ELF generation. -/
def runArrFir (cfg : Config) (fir : Fir.Program) (c : ArrFirCert)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err ArrFirArtifact := do
  let f ← runArrFirFront cfg fir c.own ll
  let provenance := cfg.provenance.getD (.ixir1Policy default 3 1)
  let rcEnv := f.env cfg.env
  let xv ← (Xv.Select.select f.lowered.program).mapError Err.ofSelect
  (Xv.Validate.program rcEnv xv c.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv c.alloc).mapError fun message =>
    { stage := .alloc, code := "alloc.apply", message }
  let backendCfg : Backend.Config :=
    { f.lowered.config provenance with
      layouts := some c.frames
      order := some c.order
      reps := f.reps
      env := rcEnv }
  let (stacked, program, exports) ← (Backend.lay xl backendCfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports provenance).mapError Err.ofBackend
  return { front := f, xv, xl, stacked, program, exports, backend }

/-- Unified clobber environment for `Front`: uses tight per-proc `layout.arrEnv base` on
array-using programs and preserves `layout.env base` identically on array-free programs. -/
def Front.envUnified (f : Front) (base : Xv.Xl.Env) : Xv.Xl.Env :=
  if f.fir.hasArrPrim then f.layout.arrEnv base else f.layout.env base

/-- Source-level unified plain-RC front replay (`Fir.lowerArr` + `Cfg.Rc.Public.lowerUnified`).
Identical to `runFront` on all array-free programs (`Fir.Proof.lowerArr_eq_lower_of_arrFree`). -/
def runFrontUnified (cfg : Config) (P : Src.Program) (c : Cert)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Front := do
  let (src, checked) ← Recheck.front cfg P c.base
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let anf ← Recheck.anfOf c.base src lam
  let rawFir ← (Fir.lowerArr anf).mapError Err.ofFir
  let fir := Own.Plain.FirOpt.run rawFir
  let own ← (Own.Plain.Certificate.admit fir c.own).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate fir own.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := if fir.hasArrPrim then candidate₀ else Cfg.Rc.Raw.withLayout fir candidate₀
  unless Cfg.Rc.checkScopedProgramAuto fir own.bodies candidate own.borrows own.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  let lowered ← (Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names } fir own.bodies candidate own.borrows own.uniqs ll).mapError
    fun message => { stage := .rt, code := "rc.lower", message }
  return {
    src, checked, lam, anf, fir, own, cfg := candidate
    lowered := lowered.runtime, drop := lowered.drop }

/-- Source-level unified plain-RC replay. Identical to `run` on all array-free programs. -/
def runUnified (cfg : Config) (P : Src.Program) (c : Cert)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Artifact := do
  let f ← runFrontUnified cfg P c ll
  let root := (f.src.roots.head?.map (·.1)).getD default
  let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
  let cfg := { cfg with provenance := some provenance }
  let rcEnv := f.envUnified (Recheck.replayEnv cfg c.base)
  let xv ← (Xv.Select.select f.lowered.program).mapError Err.ofSelect
  (Xv.Validate.program rcEnv xv c.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv c.base.alloc).mapError fun message =>
    { stage := .alloc, code := "alloc.apply", message }
  let backendCfg := { Recheck.backendConfig cfg f.lowered root c.base with reps := f.reps, env := rcEnv }
  let (stacked, program, exports) ← (Backend.lay xl backendCfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports provenance).mapError Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  return { front := f, backend, roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows }

/-- Source-level unified plain-RC replay enforcing all written `@borrowed`/`@unique`
mode contracts (`Own.Plain.writtenHonouredE`, O1 / DO-25): refuses fail-closed with
`assert.contract.written` whenever a written contract is not verified. -/
def runUnifiedHonoured (cfg : Config) (P : Src.Program) (c : Cert)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Artifact := do
  let art ← runUnified cfg P c ll
  let enriched := Own.Plain.enrichWrittenContractsFrom art.front.src art.front.anf art.front.fir
  (Own.Plain.writtenHonouredE enriched art.front.own.borrows art.front.own.uniqs).mapError
    fun message => { stage := .cert, code := "assert.contract.written", message }
  return art

theorem runUnifiedHonoured_ok {cfg : Config} {P : Src.Program} {c : Cert}
    {ll : Rt.Rc.Array.ListLayout} {art : Artifact}
    (h : runUnifiedHonoured cfg P c ll = .ok art) :
    runUnified cfg P c ll = .ok art ∧
    Own.Plain.writtenHonoured
      (Own.Plain.enrichWrittenContractsFrom art.front.src art.front.anf art.front.fir)
      art.front.own.borrows art.front.own.uniqs = true := by
  unfold runUnifiedHonoured at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hr : runUnified cfg P c ll with
  | error e => simp [hr] at h
  | ok a =>
    simp only [hr] at h
    cases hw : Own.Plain.writtenHonouredE
        (Own.Plain.enrichWrittenContractsFrom a.front.src a.front.anf a.front.fir)
        a.front.own.borrows a.front.own.uniqs with
    | error e => simp [hw] at h
    | ok u =>
      cases u
      simp only [hw, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, by simp [Own.Plain.writtenHonoured, hw, Except.isOk, Except.toBool]⟩

end IxCC.Recheck.RcReplay
