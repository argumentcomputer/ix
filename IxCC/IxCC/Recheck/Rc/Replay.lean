import IxCC.Own.Plain.Certificate
import IxCC.Own.Plain.Sink
import IxCC.Cfg.Rc.Public
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.Scoped
import IxCC.Recheck.Run
import IxCC.Recheck.JsonFlat

set_option autoImplicit false
namespace IxCC.Recheck.RcReplay
open Lean (Json)

structure Cert where
  base : Recheck.Cert
  own : Json

/-- How deep the ownership code may nest once read back from its flat form
(`JsonFlat.expand`): the ownership decoder's own bound (`Own.Plain.Certificate.maxDepth`, which
refuses anything deeper) and the levels above the code (the envelope and the function map). -/
def ownJsonDepth : Nat := Own.Plain.Certificate.maxDepth + 64

/-- The certificate's text. The ownership code is written flat (`JsonFlat.compact`) when it
nests deeper than `JsonFlat.flatAbove`, as a long function's does, so that the text stays within
the reader's nesting limit (`Src.Hints.maxJsonDepth`); otherwise it is written as is. -/
def Cert.toText (c : Cert) : String :=
  (Json.arr #[.str "ixcc/rc-cert/2", CertJson.cert c.base, JsonFlat.compact c.own]).compress

/-- The certificate a text holds: the text within the JSON limits (`CertJson.checkJsonText`), the
envelope, the base certificate, and the ownership code, read back from its flat form when it is
one (`JsonFlat.expand`, nested at most `ownJsonDepth` deep). -/
def Cert.ofText (text : String) : Except String Cert := do
  CertJson.checkJsonText text
  let json ← Json.parse text
  match (← json.getArr?).toList with
  | [.str "ixcc/rc-cert/2", base, own] =>
    return { base := ← CertJson.cert? base, own := ← JsonFlat.expand own ownJsonDepth }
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
  let fir := Own.Plain.Sink.run rawFir
  let own ← (Own.Plain.Certificate.admit fir c.own).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate fir own.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := Cfg.Rc.Raw.withLayout fir candidate₀
  unless Cfg.Rc.checkScopedProgram fir own.bodies candidate own.borrows own.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  let lowered ← (Cfg.Rc.Public.lower { names := cfg.names } fir own.bodies candidate own.borrows own.uniqs).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  return {
    src, checked, lam, anf, fir, own, cfg := candidate
    lowered := lowered.runtime, drop := lowered.drop }

/-- Existing backend validators with the single additional raw-word export
representation. A returned pointer must never be tagged as a Nat argument. -/
def backTyped (cfg : Config) (f : Front) (root : Ixon.Address) (c : Recheck.Cert) :
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) := do
  let xv ← (Xv.Select.select f.lowered.program).mapError Err.ofSelect
  (Xv.Validate.program (f.env cfg.env) xv c.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv c.alloc).mapError fun message =>
    { stage := .alloc, code := "alloc.apply", message }
  let backendCfg := { Recheck.backendConfig cfg f.lowered root c with reps := f.reps, env := f.env cfg.env }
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
* Array-using programs lower through `Cfg.Rc.ArrayPublic.lower` (tagged registers, unified
  `Gen.decArr`, boxed array runtime procedures, and full caller-saved clobbers `cfg.env`). -/

/-- Certificate for direct FIR-level certified RC compilation (including array primitives). -/
structure ArrFirCert where
  own : Json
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

/-- On the array route, `Gen.decArr` and the boxed array runtime procedures use the default
full caller-saved clobber environment `base`; array-free programs retain `layout.env base`. -/
def ArrFirFront.env (f : ArrFirFront) (base : Xv.Xl.Env) : Xv.Xl.Env :=
  if f.fir.hasArrPrim then base else f.layout.env base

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
def runArrFirFront (cfg : Config) (fir : Fir.Program) (ownJson : Json)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err ArrFirFront := do
  let own ← (Own.Plain.Certificate.admit fir ownJson).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate fir own.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := if fir.hasArrPrim then candidate₀ else Cfg.Rc.Raw.withLayout fir candidate₀
  unless Cfg.Rc.checkScopedProgram fir own.bodies candidate own.borrows own.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  let lowered ← (Cfg.Rc.Public.lowerUnified { names := cfg.names } fir own.bodies candidate own.borrows own.uniqs ll).mapError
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

/-- Unified clobber environment for `Front`: uses `base` on array-using programs and preserves
`layout.env base` identically on array-free programs. -/
def Front.envUnified (f : Front) (base : Xv.Xl.Env) : Xv.Xl.Env :=
  if f.fir.hasArrPrim then base else f.layout.env base

/-- Source-level unified plain-RC front replay (`Fir.lowerArr` + `Cfg.Rc.Public.lowerUnified`).
Identical to `runFront` on all array-free programs (`Fir.Proof.lowerArr_eq_lower_of_arrFree`). -/
def runFrontUnified (cfg : Config) (P : Src.Program) (c : Cert)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Front := do
  let (src, checked) ← Recheck.front cfg P c.base
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let anf ← Recheck.anfOf c.base src lam
  let rawFir ← (Fir.lowerArr anf).mapError Err.ofFir
  let fir := Own.Plain.Sink.run rawFir
  let own ← (Own.Plain.Certificate.admit fir c.own).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate fir own.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := if fir.hasArrPrim then candidate₀ else Cfg.Rc.Raw.withLayout fir candidate₀
  unless Cfg.Rc.checkScopedProgram fir own.bodies candidate own.borrows own.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  let lowered ← (Cfg.Rc.Public.lowerUnified { names := cfg.names } fir own.bodies candidate own.borrows own.uniqs ll).mapError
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
  let rcEnv := f.envUnified cfg.env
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

end IxCC.Recheck.RcReplay
