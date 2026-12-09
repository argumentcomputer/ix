import IxCC.Recheck.Rc.Replay
import IxCC.Recheck.Rc.Produce
import IxCC.Recheck.Rc.Proof.UnifiedSound
import IxCC.Own.Plain.Proof.Certificate
import IxCC.Exe.Plain.Exe

/-! # Pure algebraic plain-RC certificate replay (`IxCC.Recheck.Rc.RawReplay`)

Replays a plain-RC ownership certificate directly from algebraic structures
(`RcRawCert`, `RawBodyMap`, `RawCode`) with an inductive error enum
(`RawReplayError`) — zero `Lean.Json` parsing and zero `String` error formatting
on the execution path.

Soundness (`runRaw_to_run`, `runRaw_sound`, `runRaw_sound_at`,
`runRaw_plain_exe_sound`) is established by constructing a proof-only JSON
certificate `c.toCert` and proving that any `RcRawCert` accepted by `runRaw`
produces the exact same `Artifact` as `RcReplay.runUnified` on `c.toCert`, reusing all
existing `RcReplay` refinement and standalone-executable theorems unchanged. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

/-! ## Algebraic plain-RC certificate and error enum -/

/-- Typed refusal reasons for pure algebraic plain-RC replay (zero `String`). -/
inductive RawReplayError where
  | front
  | erase
  | anf
  | fir
  | paramLimit
  | decodeDepth
  | decodeCtor
  | decodeShape
  | decodeBorrows
  | decodeUniqs
  | capturedBudget
  | ownCheck
  | writtenContract
  | rcGenerate
  | rcScope
  | rootParams
  | rcLower
  | select
  | validate
  | allocApply
  | backendLay
  | sharedSymbols
  | backendFinish
  deriving DecidableEq, Repr, Inhabited

/-- Algebraic ownership control skeleton mirroring `Own.Plain.Certificate` without
`Lean.Json` or `String` tags. -/
inductive RawCode where
  | act (a : Own.Plain.Action) (k : RawCode)
  | bind (k : RawCode)
  | reset (slot : Nat) (x : Fir.Var) (ctorIdx : Nat) (fields : List (Option Fir.Var))
      (uniq : Bool) (k : RawCode)
  | reuse (slot : Nat) (uniq : Bool) (k : RawCode)
  | dropSlot (slot : Nat) (k : RawCode)
  | ensureUnique (k : RawCode)
  | join (captured : List Fir.Var) (body next : RawCode)
  | jump
  | case (alts : List RawCode) (dflt : Option RawCode)
  | ret
  | tail
  | trap
  deriving Inhabited

/-- Complete body-map skeleton mirroring `Src.NatMap Fir.Fun`. -/
inductive RawBodyMap where
  | leaf
  | node (val : Option RawCode) (zero one : RawBodyMap)
  deriving Inhabited

/-- Pure algebraic plain-RC certificate: base recheck certificate plus algebraic
ownership bodies, borrow masks, and uniqueness signatures (zero `Lean.Json`,
zero `String`). -/
structure RcRawCert where
  base : Recheck.Cert
  bodies : RawBodyMap
  borrows : List (Fir.FunId × List Bool) := []
  uniqs : List (Fir.FunId × List Bool × Bool) := []
  deriving Inhabited

/-! ## Algebraic encoding helpers (untrusted producer convenience) -/

mutual
/-- Project a checked `Own.Plain.Code` body into its algebraic `RawCode` skeleton. -/
def RawCode.ofCode (ctors : List Lam.CtorInfo) : Own.Plain.Code → RawCode
  | .act a k => .act a (RawCode.ofCode ctors k)
  | .bind _ _ k => .bind (RawCode.ofCode ctors k)
  | .reset s x ctor fields uniq k =>
    .reset s x (Own.Plain.Certificate.ctorIndexOf ctors ctor.key) fields uniq
      (RawCode.ofCode ctors k)
  | .reuse _ s _ _ uniq k => .reuse s uniq (RawCode.ofCode ctors k)
  | .dropSlot s k => .dropSlot s (RawCode.ofCode ctors k)
  | .ensureUnique _ _ k => .ensureUnique (RawCode.ofCode ctors k)
  | .jp _ _ captured _ b k => .join captured (RawCode.ofCode ctors b) (RawCode.ofCode ctors k)
  | .jmp .. => .jump
  | .case _ alts dflt => .case (RawCode.ofAlts ctors alts) (RawCode.ofOpt ctors dflt)
  | .ret .. => .ret
  | .tcall .. => .tail
  | .trap => .trap

def RawCode.ofAlts (ctors : List Lam.CtorInfo) : List Own.Plain.Alt → List RawCode
  | [] => []
  | .mk _ b :: bs => RawCode.ofCode ctors b :: RawCode.ofAlts ctors bs

def RawCode.ofOpt (ctors : List Lam.CtorInfo) : Option Own.Plain.Code → Option RawCode
  | none => none
  | some c => some (RawCode.ofCode ctors c)
end

/-- Project a `Src.NatMap Own.Plain.Code` into a `RawBodyMap`. -/
def RawBodyMap.ofCodeMap (ctors : List Lam.CtorInfo) : Src.NatMap Own.Plain.Code → RawBodyMap
  | .leaf => .leaf
  | .node val zero one =>
    .node (RawCode.ofOpt ctors val) (RawBodyMap.ofCodeMap ctors zero)
      (RawBodyMap.ofCodeMap ctors one)

/-- Build an algebraic `RcRawCert` directly from a base certificate and ownership maps. -/
def RcRawCert.ofOwned (base : Recheck.Cert) (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) : RcRawCert :=
  { base
    bodies := RawBodyMap.ofCodeMap F.ctors bodies
    borrows := borrows.toList.filter fun p => p.2.any id
    uniqs := uniqs.toList.filterMap fun (f, (us, retU)) =>
      if us.any id || retU then some (f, us, retU) else none }

/-! ## Pure algebraic decoding and ownership admission -/

mutual
/-- Decode a `RawCode` against a `Fir.Code` body within `fuel` nesting depth. -/
def decodeRawCode (ctors : List Lam.CtorInfo) :
    Nat → RawCode → Fir.Code → Except RawReplayError Own.Plain.Code
  | 0, _, _ => .error .decodeDepth
  | fuel + 1, raw, source =>
    match raw, source with
    | .act a k, source => do
      let k' ← decodeRawCode ctors fuel k source
      pure (.act a k')
    | .bind k, .bind x r next => do
      let k' ← decodeRawCode ctors fuel k next
      pure (.bind x r k')
    | .reset s x ci fs u k, source => do
      let some lamCtor := ctors[ci]? | throw .decodeCtor
      let some info := Fir.CtorInfo.ofKey ctors lamCtor.key | throw .decodeCtor
      let k' ← decodeRawCode ctors fuel k source
      pure (.reset s x info fs u k')
    | .reuse s u k, .bind x (.ctor c args) next => do
      let k' ← decodeRawCode ctors fuel k next
      pure (.reuse x s c args u k')
    | .dropSlot s k, source => do
      let k' ← decodeRawCode ctors fuel k source
      pure (.dropSlot s k')
    | .ensureUnique k, .bind dst (.arg (.var src)) next => do
      let k' ← decodeRawCode ctors fuel k next
      pure (.ensureUnique dst src k')
    | .join captured b k, .jp label params rec body next => do
      let b' ← decodeRawCode ctors fuel b body
      let k' ← decodeRawCode ctors fuel k next
      pure (.jp label params captured rec b' k')
    | .jump, .jmp j as => pure (.jmp j as)
    | .case branches fallback, .case x alts dflt => do
      let alts' ← decodeRawAlts ctors fuel branches alts
      let dflt' ← decodeRawOpt ctors fuel fallback dflt
      pure (.case x alts' dflt')
    | .ret, .ret a => pure (.ret a)
    | .tail, .tcall f as => pure (.tcall f as)
    | .trap, .trap => pure .trap
    | _, _ => .error .decodeShape

def decodeRawAlts (ctors : List Lam.CtorInfo) :
    Nat → List RawCode → List Fir.Alt → Except RawReplayError (List Own.Plain.Alt)
  | _, [], [] => pure []
  | fuel + 1, r :: rs, .mk key body :: bs => do
    let b' ← decodeRawCode ctors fuel r body
    let bs' ← decodeRawAlts ctors fuel rs bs
    pure (.mk key b' :: bs')
  | 0, _, _ => .error .decodeDepth
  | _, _, _ => .error .decodeShape

def decodeRawOpt (ctors : List Lam.CtorInfo) :
    Nat → Option RawCode → Option Fir.Code → Except RawReplayError (Option Own.Plain.Code)
  | _, none, none => pure none
  | fuel + 1, some r, some body => do
    let b' ← decodeRawCode ctors fuel r body
    pure (some b')
  | 0, _, _ => .error .decodeDepth
  | _, _, _ => .error .decodeShape
end

/-- Decode a `RawBodyMap` against `F.funs` within `fuel` depth. -/
def decodeRawBodyMap (ctors : List Lam.CtorInfo) :
    Nat → RawBodyMap → Src.NatMap Fir.Fun → Except RawReplayError (Src.NatMap Own.Plain.Code)
  | 0, _, _ => .error .decodeDepth
  | _ + 1, .leaf, .leaf => pure .leaf
  | fuel + 1, .node val zero one, .node fd zs os => do
    let body ← decodeRawOpt ctors fuel val (fd.map (·.body))
    let z' ← decodeRawBodyMap ctors fuel zero zs
    let o' ← decodeRawBodyMap ctors fuel one os
    pure (.node body z' o')
  | _ + 1, _, _ => .error .decodeShape

/-- Build `BorrowSigs` from an algebraic list, rejecting duplicate function entries. -/
def decodeRawBorrowsAux :
    List (Fir.FunId × List Bool) → Own.Plain.BorrowSigs → Except RawReplayError Own.Plain.BorrowSigs
  | [], m => pure m
  | (f, bs) :: rest, m =>
    if m.contains f then .error .decodeBorrows
    else decodeRawBorrowsAux rest (m.insert f bs)

def decodeRawBorrows (items : List (Fir.FunId × List Bool)) :
    Except RawReplayError Own.Plain.BorrowSigs :=
  decodeRawBorrowsAux items .leaf

/-- Build `UniqSigs` from an algebraic list, rejecting duplicate function entries. -/
def decodeRawUniqsAux :
    List (Fir.FunId × List Bool × Bool) → Own.Plain.UniqSigs →
      Except RawReplayError Own.Plain.UniqSigs
  | [], m => pure m
  | (f, us, retU) :: rest, m =>
    if m.contains f then .error .decodeUniqs
    else decodeRawUniqsAux rest (m.insert f (us, retU))

def decodeRawUniqs (items : List (Fir.FunId × List Bool × Bool)) :
    Except RawReplayError Own.Plain.UniqSigs :=
  decodeRawUniqsAux items .leaf

/-- Pure algebraic ownership admission: enforces parameter total, decodes algebraic
bodies/borrows/uniqs, enforces captured-work budget, and runs `Own.Plain.checkOwned`. -/
def admitRaw (F : Fir.Program) (c : RcRawCert)
    (budget : Nat := Own.Plain.Certificate.capturedBudget F) (params : Nat := Anf.maxParamTotal) :
    Except RawReplayError Own.Plain.Program := do
  unless Own.Plain.Certificate.paramTotal F ≤ params do throw .paramLimit
  let bodies ← decodeRawBodyMap F.ctors Own.Plain.Certificate.maxDepth c.bodies F.funs
  let borrows ← decodeRawBorrows c.borrows
  let uniqs ← decodeRawUniqs c.uniqs
  unless Own.Plain.Certificate.capturedWork bodies ≤ budget do throw .capturedBudget
  if Own.Plain.checkOwnedAuto F bodies borrows uniqs then
    pure { source := F, bodies, borrows, uniqs }
  else
    throw .ownCheck

/-! ## Pure algebraic replay (`runFrontRaw`, `runRawFull`, `runRaw`) -/

/-- Pure `Bool` root parameter count check (zero `String` error formatting). -/
def checkParamsRaw (C : Cfg.Program) (es : List Fir.FunId) : Bool :=
  es.all fun f => decide (Recheck.cfgParams C f ≤ Recheck.maxParams)

/-- Pure algebraic front-half plain-RC replay (unified 12/12 array semantics). -/
def runFrontRaw (cfg : Config) (P : Src.Program) (c : RcRawCert) :
    Except RawReplayError Front := do
  let (src, checked) ← (Recheck.front cfg P c.base).mapError fun _ => .front
  let (lam, _) ← (Lam.erase src checked).mapError fun _ => .erase
  let anf ← (Recheck.anfOf c.base src lam).mapError fun _ => .anf
  let rawFir ← (Fir.lowerArr anf).mapError fun _ => .fir
  let fir := Own.Plain.FirOpt.run rawFir
  let own ← admitRaw fir c
  let some candidate₀ := Cfg.Rc.generate fir own.bodies | throw .rcGenerate
  let candidate := if fir.hasArrPrim then candidate₀ else Cfg.Rc.Raw.withLayout fir candidate₀
  unless Cfg.Rc.checkScopedProgramAuto fir own.bodies candidate own.borrows own.uniqs do
    throw .rcScope
  unless checkParamsRaw candidate.base candidate.base.exports do
    throw .rootParams
  let lowered ← (Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names } fir own.bodies candidate
    own.borrows own.uniqs).mapError fun _ => .rcLower
  pure {
    src, checked, lam, anf, fir, own, cfg := candidate
    lowered := lowered.runtime, drop := lowered.drop }

/-- Pure algebraic back-half replay returning selected/allocated IR alongside typed x86
(unified `envUnified` clobber environment). -/
def backTypedRaw (cfg : Config) (f : Front) (root : Ixon.Address) (c : Recheck.Cert) :
    Except RawReplayError (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) := do
  let rcEnv := f.envUnified (Recheck.replayEnv cfg c)
  let xv ← (Xv.Select.select f.lowered.program).mapError fun _ => .select
  let () ← (Xv.Validate.program rcEnv xv c.alloc).mapError fun _ => .validate
  let xl ← (Xv.Alloc.applyProgram xv c.alloc).mapError fun _ => .allocApply
  let backendCfg :=
    { Recheck.backendConfig cfg f.lowered root c with reps := f.reps, env := rcEnv }
  let (stacked, program, exports) ← (Backend.lay xl backendCfg).mapError fun _ => .backendLay
  pure (xv, xl, stacked, program, exports)

/-- Full output of `runRawFull`, retaining `(xv, xl)` so projecting to
`Recheck.Artifact` requires zero duplicate selection or allocation passes. -/
structure RawFull where
  artifact : Artifact
  xv : Xv.VProgram
  xl : Xv.LProgram

/-- Project a `RawFull` result to `Recheck.Artifact` without re-running selection
or allocation. -/
def RawFull.toRecheckArtifact (r : RawFull) : Recheck.Artifact :=
  { src := r.artifact.front.src
    checked := r.artifact.front.checked
    lam := r.artifact.front.lam
    anf := r.artifact.front.anf
    fir := r.artifact.front.fir
    own := Own.immortal r.artifact.front.fir
    cfg := r.artifact.front.cfg.base
    lowered := r.artifact.front.lowered
    xv := r.xv
    xl := r.xl
    backend := r.artifact.backend
    roots := r.artifact.roots }

/-- Pure algebraic plain-RC replay returning `RawFull` (zero `Lean.Json`, zero
`String` error construction). -/
def runRawFull (cfg : Config) (P : Src.Program) (c : RcRawCert) :
    Except RawReplayError RawFull := do
  let f ← runFrontRaw cfg P c
  let root := (f.src.roots.head?.map (·.1)).getD default
  let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
  let cfg' := { cfg with provenance := some provenance }
  let (xv, xl, stacked, program, exports) ← backTypedRaw cfg' f root c.base
  unless (Recheck.sharedSymbol? stacked.exports).isNone do
    throw .sharedSymbols
  let backend ← (Backend.finish xl.main stacked program exports provenance).mapError
    fun _ => .backendFinish
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  let artifact : Artifact :=
    { front := f, backend, roots := Recheck.rootsOf cfg' f.src f.cfg.base f.lowered rows }
  pure { artifact, xv, xl }

/-- Pure algebraic plain-RC replay returning `RcReplay.Artifact` directly. -/
def runRaw (cfg : Config) (P : Src.Program) (c : RcRawCert) :
    Except RawReplayError Artifact :=
  (runRawFull cfg P c).map RawFull.artifact

/-- Pure algebraic plain-RC replay enforcing all written `@borrowed`/`@unique`
mode contracts (`Own.Plain.writtenHonoured`, O1 / DO-25). -/
def runRawFullHonoured (cfg : Config) (P : Src.Program) (c : RcRawCert) :
    Except RawReplayError RawFull := do
  let r ← runRawFull cfg P c
  let enriched := Own.Plain.enrichWrittenContractsFrom r.artifact.front.src r.artifact.front.anf r.artifact.front.fir
  unless Own.Plain.writtenHonoured enriched r.artifact.front.own.borrows r.artifact.front.own.uniqs do
    throw .writtenContract
  pure r

/-- Pure algebraic plain-RC replay enforcing written mode contracts, returning `Artifact`. -/
def runRawHonoured (cfg : Config) (P : Src.Program) (c : RcRawCert) :
    Except RawReplayError Artifact :=
  (runRawFullHonoured cfg P c).map RawFull.artifact

/-! ## Proof-only JSON witness and exact bridge to `RcReplay.runUnified`

None of the definitions below are called by `runRaw` or `runRawFull`; they exist
solely to discharge `RcReplay.runUnified cfg P c.toCert = .ok a` so every existing
`RcReplay` and `Exe.Plain.Rc` theorem applies immediately. -/

open Lean (Json)
open IxCC.Recheck.CertJson (arr nat str)
open IxCC.Own.Plain.Certificate (formatV3 optVar)

mutual
/-- Proof-only JSON rendering of `RawCode` matching `Own.Plain.Certificate.code?`. -/
def RawCode.toJson : RawCode → Json
  | .act a k => arr [str "act", Own.Plain.Certificate.action a, k.toJson]
  | .bind k => arr [str "bind", k.toJson]
  | .reset s x ci fs u k =>
    arr [str "reset", nat s, nat x, nat ci, arr (fs.map optVar), nat (if u then 1 else 0), k.toJson]
  | .reuse s u k => arr [str "reuse", nat s, nat (if u then 1 else 0), k.toJson]
  | .dropSlot s k => arr [str "dropSlot", nat s, k.toJson]
  | .ensureUnique k => arr [str "ensureUnique", k.toJson]
  | .join captured b k => arr [str "join", arr (captured.map nat), b.toJson, k.toJson]
  | .jump => arr [str "jump"]
  | .case alts dflt => arr [str "case", arr (RawCode.altsToJson alts), RawCode.optToJson dflt]
  | .ret => arr [str "return"]
  | .tail => arr [str "tail"]
  | .trap => arr [str "trap"]

def RawCode.altsToJson : List RawCode → List Json
  | [] => []
  | r :: rs => r.toJson :: RawCode.altsToJson rs

def RawCode.optToJson : Option RawCode → Json
  | none => .null
  | some r => r.toJson
end

/-- Proof-only JSON rendering of `RawBodyMap`. -/
def RawBodyMap.toJson : RawBodyMap → Json
  | .leaf => arr [str "leaf"]
  | .node val zero one =>
    arr [str "node", RawCode.optToJson val, zero.toJson, one.toJson]

/-- Proof-only JSON rendering of a borrow/uniqueness list. -/
def borrowsToJson (bs : List (Fir.FunId × List Bool)) : Json :=
  arr (bs.map fun (f, mask) => arr [nat f, Own.Plain.Certificate.borrowMask mask])

/-- Proof-only JSON rendering of a uniqueness signature list. -/
def uniqsToJson (us : List (Fir.FunId × List Bool × Bool)) : Json :=
  arr (us.map fun (f, mask, retU) =>
    arr [nat f, Own.Plain.Certificate.borrowMask mask, nat (if retU then 1 else 0)])

/-- Proof-only `ixcc/own-plain/3` JSON payload for `c`. -/
def RcRawCert.toOwnJson (c : RcRawCert) : Json :=
  arr [str formatV3, c.bodies.toJson, borrowsToJson c.borrows, uniqsToJson c.uniqs]

/-- Proof-only `RcReplay.Cert` corresponding to `c`. -/
def RcRawCert.toCert (c : RcRawCert) : Cert :=
  { base := c.base, own := c.toOwnJson }

private theorem getArr_arr (xs : List Json) : CertJson.getArr (arr xs) = .ok xs := by
  rfl

private theorem getNat_nat (n : Nat) : (nat n).getNat? = .ok n := by
  rfl

private theorem mapM_nat_getNat : ∀ (ns : List Nat),
    (ns.map nat).mapM CertJson.getNat = .ok ns
  | [] => rfl
  | n :: ns => by
    simp only [List.map_cons, List.mapM_cons, CertJson.getNat, getNat_nat, bind, Except.bind,
      mapM_nat_getNat ns, pure, Except.pure]

private theorem nats_of_map_nat (ns : List Nat) :
    CertJson.nats (arr (ns.map nat)) = .ok ns := by
  simp only [CertJson.nats, CertJson.listOf, getArr_arr, mapM_nat_getNat, bind, Except.bind]

private theorem optVar?_optVar : ∀ (v : Option Fir.Var),
    Own.Plain.Certificate.optVar? (optVar v) = .ok v
  | none => rfl
  | some _ => rfl

private theorem mapM_optVar : ∀ (fs : List (Option Fir.Var)),
    (fs.map optVar).mapM Own.Plain.Certificate.optVar? = .ok fs
  | [] => rfl
  | v :: fs => by
    simp only [List.map_cons, List.mapM_cons, optVar?_optVar, bind, Except.bind,
      mapM_optVar fs, pure, Except.pure]

private theorem action?_action : ∀ (a : Own.Plain.Action),
    Own.Plain.Certificate.action? (Own.Plain.Certificate.action a) = .ok a
  | .inc x n => by
    simp [Own.Plain.Certificate.action, Own.Plain.Certificate.action?, getArr_arr, getNat_nat,
      str, bind, Except.bind, pure, Except.pure]
  | .dec x => by
    simp [Own.Plain.Certificate.action, Own.Plain.Certificate.action?, getArr_arr, getNat_nat,
      str, bind, Except.bind, pure, Except.pure]

private theorem mapM_borrowMask : ∀ (bs : List Bool),
    (bs.map fun b => nat (if b then 1 else 0)).mapM
      (fun x => do
        match ← x.getNat? with
        | 0 => pure false
        | 1 => pure true
        | _ => throw "own.cert.borrows: expected 0 or 1 borrow flag") = .ok bs
  | [] => rfl
  | false :: bs => by
    rw [List.map_cons, List.mapM_cons, mapM_borrowMask bs]
    rfl
  | true :: bs => by
    rw [List.map_cons, List.mapM_cons, mapM_borrowMask bs]
    rfl

private theorem borrowMask?_borrowMask (bs : List Bool) :
    Own.Plain.Certificate.borrowMask? (Own.Plain.Certificate.borrowMask bs) = .ok bs := by
  unfold Own.Plain.Certificate.borrowMask Own.Plain.Certificate.borrowMask?
  simp only [getArr_arr, bind, Except.bind]
  exact mapM_borrowMask bs

private theorem optional?_some (ctors : List Lam.CtorInfo) (fuel : Nat) (j : Json) (body : Fir.Code) :
    Own.Plain.Certificate.optional? ctors (fuel + 1) j (some body) =
      (do
        let b ← Own.Plain.Certificate.code? ctors fuel j body
        pure (some b)) := by
  cases j <;> rfl

private theorem decodeRawCode_to_code?_aux (ctors : List Lam.CtorInfo) :
    ∀ (fuel : Nat),
      (∀ (r : RawCode) (src : Fir.Code) (c : Own.Plain.Code),
        decodeRawCode ctors fuel r src = .ok c →
        Own.Plain.Certificate.code? ctors fuel r.toJson src = .ok c) ∧
      (∀ (rs : List RawCode) (alts : List Fir.Alt) (out : List Own.Plain.Alt),
        decodeRawAlts ctors fuel rs alts = .ok out →
        Own.Plain.Certificate.alternatives? ctors fuel (RawCode.altsToJson rs) alts = .ok out) ∧
      (∀ (or : Option RawCode) (os : Option Fir.Code) (out : Option Own.Plain.Code),
        decodeRawOpt ctors fuel or os = .ok out →
        Own.Plain.Certificate.optional? ctors fuel (RawCode.optToJson or) os = .ok out)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro r src c h; cases h
    · intro rs alts out h
      cases rs <;> cases alts <;> simp [decodeRawAlts, RawCode.altsToJson,
        Own.Plain.Certificate.alternatives?, pure, Except.pure] at h ⊢
      exact h
    · intro or os out h
      cases or <;> cases os <;> simp [decodeRawOpt, RawCode.optToJson,
        Own.Plain.Certificate.optional?, pure, Except.pure] at h ⊢
      exact h
  | fuel + 1 => by
    obtain ⟨ihCode, ihAlts, ihOpt⟩ := decodeRawCode_to_code?_aux ctors fuel
    refine ⟨?_, ?_, ?_⟩
    · intro r src c h
      cases r with
      | act a k =>
        simp only [decodeRawCode, bind, Except.bind, pure, Except.pure] at h
        cases hk : decodeRawCode ctors fuel k src with
        | error e => rw [hk] at h; cases h
        | ok k' =>
          rw [hk] at h; cases h
          simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
            action?_action, ihCode k src k' hk, bind, Except.bind, pure, Except.pure]
      | bind k =>
        cases src with
        | bind x r next =>
          simp only [decodeRawCode, bind, Except.bind, pure, Except.pure] at h
          cases hk : decodeRawCode ctors fuel k next with
          | error e => rw [hk] at h; cases h
          | ok k' =>
            rw [hk] at h; cases h
            simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
              ihCode k next k' hk, bind, Except.bind, pure, Except.pure]
        | _ => cases h
      | reset s x ci fs u k =>
        simp only [decodeRawCode, bind, Except.bind, pure, Except.pure] at h
        cases hci : ctors[ci]? with
        | none => simp only [hci] at h; cases h
        | some lamCtor =>
          simp only [hci] at h
          cases hinfo : Fir.CtorInfo.ofKey ctors lamCtor.key with
          | none => simp only [hinfo] at h; cases h
          | some info =>
            simp only [hinfo] at h
            cases hk : decodeRawCode ctors fuel k src with
            | error e => simp only [hk] at h; cases h
            | ok k' =>
              simp only [hk] at h; cases h
              cases u <;>
                simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
                  getNat_nat, hci, hinfo, mapM_optVar, ihCode k src k' hk,
                  Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      | reuse s u k =>
        cases src with
        | bind x rhs next =>
          cases rhs with
          | ctor ctorInfo args =>
            simp only [decodeRawCode, bind, Except.bind, pure, Except.pure] at h
            cases hk : decodeRawCode ctors fuel k next with
            | error e => rw [hk] at h; cases h
            | ok k' =>
              rw [hk] at h; cases h
              cases u <;>
                simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
                  getNat_nat, ihCode k next k' hk, Bool.false_eq_true, ↓reduceIte,
                  bind, Except.bind, pure, Except.pure]
          | _ => cases h
        | _ => cases h
      | dropSlot s k =>
        simp only [decodeRawCode, bind, Except.bind, pure, Except.pure] at h
        cases hk : decodeRawCode ctors fuel k src with
        | error e => rw [hk] at h; cases h
        | ok k' =>
          rw [hk] at h; cases h
          simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
            getNat_nat, ihCode k src k' hk, bind, Except.bind, pure, Except.pure]
      | ensureUnique k =>
        cases src with
        | bind dst rhs next =>
          cases rhs with
          | arg a =>
            cases a with
            | var vsrc =>
              simp only [decodeRawCode, bind, Except.bind, pure, Except.pure] at h
              cases hk : decodeRawCode ctors fuel k next with
              | error e => rw [hk] at h; cases h
              | ok k' =>
                rw [hk] at h; cases h
                simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
                  ihCode k next k' hk, bind, Except.bind, pure, Except.pure]
            | _ => cases h
          | _ => cases h
        | _ => cases h
      | join captured b k =>
        cases src with
        | jp label params rec body next =>
          simp only [decodeRawCode, bind, Except.bind, pure, Except.pure] at h
          cases hb : decodeRawCode ctors fuel b body with
          | error e => rw [hb] at h; cases h
          | ok b' =>
            rw [hb] at h
            cases hk : decodeRawCode ctors fuel k next with
            | error e => rw [hk] at h; cases h
            | ok k' =>
              rw [hk] at h; cases h
              simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
                nats_of_map_nat, ihCode b body b' hb, ihCode k next k' hk,
                bind, Except.bind, pure, Except.pure]
        | _ => cases h
      | jump =>
        cases src with
        | jmp j as =>
          cases h
          simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
            bind, Except.bind, pure, Except.pure]
        | _ => cases h
      | case branches fallback =>
        cases src with
        | case x alts dflt =>
          simp only [decodeRawCode, bind, Except.bind, pure, Except.pure] at h
          cases ha : decodeRawAlts ctors fuel branches alts with
          | error e => rw [ha] at h; cases h
          | ok alts' =>
            rw [ha] at h
            cases hd : decodeRawOpt ctors fuel fallback dflt with
            | error e => rw [hd] at h; cases h
            | ok dflt' =>
              rw [hd] at h; cases h
              simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
                ihAlts branches alts alts' ha, ihOpt fallback dflt dflt' hd,
                bind, Except.bind, pure, Except.pure]
        | _ => cases h
      | ret =>
        cases src with
        | ret a =>
          cases h
          simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
            bind, Except.bind, pure, Except.pure]
        | _ => cases h
      | tail =>
        cases src with
        | tcall f as =>
          cases h
          simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
            bind, Except.bind, pure, Except.pure]
        | _ => cases h
      | trap =>
        cases src with
        | trap =>
          cases h
          simp only [RawCode.toJson, Own.Plain.Certificate.code?, getArr_arr, str,
            bind, Except.bind, pure, Except.pure]
        | _ => cases h
    · intro rs alts out h
      cases rs with
      | nil =>
        cases alts with
        | nil =>
          cases h
          rfl
        | cons _ _ => cases h
      | cons r rs =>
        cases alts with
        | nil => cases h
        | cons a bs =>
          cases a with
          | mk key body =>
            simp only [decodeRawAlts, bind, Except.bind, pure, Except.pure] at h
            cases hb : decodeRawCode ctors fuel r body with
            | error e => rw [hb] at h; cases h
            | ok b' =>
              rw [hb] at h
              cases hbs : decodeRawAlts ctors fuel rs bs with
              | error e => rw [hbs] at h; cases h
              | ok bs' =>
                rw [hbs] at h; cases h
                simp only [RawCode.altsToJson, Own.Plain.Certificate.alternatives?,
                  ihCode r body b' hb, ihAlts rs bs bs' hbs, bind, Except.bind, pure, Except.pure]
    · intro or os out h
      cases or with
      | none =>
        cases os with
        | none => cases h; rfl
        | some _ => cases h
      | some r =>
        cases os with
        | none => cases h
        | some body =>
          simp only [decodeRawOpt, bind, Except.bind, pure, Except.pure] at h
          cases hb : decodeRawCode ctors fuel r body with
          | error e => rw [hb] at h; cases h
          | ok b' =>
            rw [hb] at h; cases h
            rw [RawCode.optToJson, optional?_some]
            simp only [ihCode r body b' hb, bind, Except.bind, pure, Except.pure]

/-- `RawCode` renders only in the nested form, so `bodyValue?` reads it as `optional?` does. -/
private theorem bodyValue?_optToJson (ctors : List Lam.CtorInfo) (fuel : Nat)
    (val : Option RawCode) (src : Option Fir.Code) :
    Own.Plain.Certificate.bodyValue? ctors fuel (RawCode.optToJson val) src =
      Own.Plain.Certificate.optional? ctors fuel (RawCode.optToJson val) src := by
  cases val with
  | none => cases src <;> rfl
  | some r => cases src <;> cases r <;> rfl

theorem decodeRawBodyMap_to_bodyMap? (ctors : List Lam.CtorInfo) :
    ∀ (fuel : Nat) (raw : RawBodyMap) (funs : Src.NatMap Fir.Fun)
      (bodies : Src.NatMap Own.Plain.Code),
      decodeRawBodyMap ctors fuel raw funs = .ok bodies →
      Own.Plain.Certificate.bodyMap? ctors fuel raw.toJson funs = .ok bodies
  | 0, _, _, _, h => by cases h
  | fuel + 1, .leaf, .leaf, bodies, h => by
    cases h
    simp [RawBodyMap.toJson, Own.Plain.Certificate.bodyMap?, getArr_arr, str,
      bind, Except.bind, pure, Except.pure]
  | fuel + 1, .leaf, .node _ _ _, _, h => by cases h
  | fuel + 1, .node _ _ _, .leaf, _, h => by cases h
  | fuel + 1, .node val zero one, .node fd zs os, bodies, h => by
    simp only [decodeRawBodyMap, bind, Except.bind, pure, Except.pure] at h
    cases hopt : decodeRawOpt ctors fuel val (fd.map (·.body)) with
    | error e => rw [hopt] at h; cases h
    | ok body =>
      rw [hopt] at h
      cases hz : decodeRawBodyMap ctors fuel zero zs with
      | error e => rw [hz] at h; cases h
      | ok z' =>
        rw [hz] at h
        cases ho : decodeRawBodyMap ctors fuel one os with
        | error e => rw [ho] at h; cases h
        | ok o' =>
          rw [ho] at h; cases h
          have hoptJ := (decodeRawCode_to_code?_aux ctors fuel).2.2 val (fd.map (·.body)) body hopt
          have hzJ := decodeRawBodyMap_to_bodyMap? ctors fuel zero zs z' hz
          have hoJ := decodeRawBodyMap_to_bodyMap? ctors fuel one os o' ho
          simp only [RawBodyMap.toJson, Own.Plain.Certificate.bodyMap?, getArr_arr, str,
            bodyValue?_optToJson, hoptJ, hzJ, hoJ, bind, Except.bind, pure, Except.pure]

private theorem decodeRawBorrowsAux_to_foldlM :
    ∀ (items : List (Fir.FunId × List Bool)) (m res : Own.Plain.BorrowSigs),
      decodeRawBorrowsAux items m = .ok res →
      (items.map fun (f, mask) => arr [nat f, Own.Plain.Certificate.borrowMask mask]).foldlM
        (fun m item => do
          match ← CertJson.getArr item with
          | [fJ, bsJ] =>
            let f ← fJ.getNat?
            if m.contains f then throw s!"own.cert.borrows: duplicate entry for f{f}"
            let bs ← Own.Plain.Certificate.borrowMask? bsJ
            pure (m.insert f bs)
          | _ => throw "own.cert.borrows: expected [funId, [0|1, ...]]") m = .ok res
  | [], m, res, h => by cases h; rfl
  | (f, bs) :: rest, m, res, h => by
    simp only [decodeRawBorrowsAux] at h
    split at h
    · cases h
    · rename_i hnc
      simp only [List.map_cons, List.foldlM_cons, getArr_arr, getNat_nat, hnc,
        Bool.false_eq_true, ↓reduceIte, borrowMask?_borrowMask,
        bind, Except.bind, pure, Except.pure]
      exact decodeRawBorrowsAux_to_foldlM rest (m.insert f bs) res h

theorem decodeRawBorrows_to_borrowMap? {items : List (Fir.FunId × List Bool)}
    {res : Own.Plain.BorrowSigs} (h : decodeRawBorrows items = .ok res) :
    Own.Plain.Certificate.borrowMap? (borrowsToJson items) = .ok res := by
  unfold Own.Plain.Certificate.borrowMap? borrowsToJson
  simp only [getArr_arr, bind, Except.bind]
  exact decodeRawBorrowsAux_to_foldlM items .leaf res h

private theorem decodeRawUniqsAux_to_foldlM :
    ∀ (items : List (Fir.FunId × List Bool × Bool)) (m res : Own.Plain.UniqSigs),
      decodeRawUniqsAux items m = .ok res →
      (items.map fun (f, mask, retU) =>
        arr [nat f, Own.Plain.Certificate.borrowMask mask, nat (if retU then 1 else 0)]).foldlM
        (fun m item => do
          match ← CertJson.getArr item with
          | [fJ, usJ, rJ] =>
            let f ← fJ.getNat?
            if m.contains f then throw s!"own.cert.uniqs: duplicate entry for f{f}"
            let us ← Own.Plain.Certificate.borrowMask? usJ
            let retU ← match ← rJ.getNat? with
              | 0 => pure false
              | 1 => pure true
              | _ => throw "own.cert.uniqs: expected 0 or 1 return uniqueness flag"
            pure (m.insert f (us, retU))
          | _ => throw "own.cert.uniqs: expected [funId, [0|1, ...], 0|1]") m = .ok res
  | [], m, res, h => by cases h; rfl
  | (f, us, retU) :: rest, m, res, h => by
    simp only [decodeRawUniqsAux] at h
    split at h
    · cases h
    · rename_i hnc
      cases retU <;>
        simp only [List.map_cons, List.foldlM_cons, getArr_arr, getNat_nat, hnc,
          Bool.false_eq_true, ↓reduceIte, borrowMask?_borrowMask,
          bind, Except.bind, pure, Except.pure]
      · exact decodeRawUniqsAux_to_foldlM rest (m.insert f (us, false)) res h
      · exact decodeRawUniqsAux_to_foldlM rest (m.insert f (us, true)) res h

theorem decodeRawUniqs_to_uniqMap? {items : List (Fir.FunId × List Bool × Bool)}
    {res : Own.Plain.UniqSigs} (h : decodeRawUniqs items = .ok res) :
    Own.Plain.Certificate.uniqMap? (uniqsToJson items) = .ok res := by
  unfold Own.Plain.Certificate.uniqMap? uniqsToJson
  simp only [getArr_arr, bind, Except.bind]
  exact decodeRawUniqsAux_to_foldlM items .leaf res h

/-- **Raw admission equals JSON admission on `c.toOwnJson`.** -/
theorem admitRaw_to_admit {F : Fir.Program} {c : RcRawCert} {budget params : Nat}
    {own : Own.Plain.Program}
    (h : admitRaw F c budget params = .ok own) :
    Own.Plain.Certificate.admit F c.toOwnJson budget params = .ok own := by
  unfold admitRaw at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · rename_i hpar
    cases hbod : decodeRawBodyMap F.ctors Own.Plain.Certificate.maxDepth c.bodies F.funs with
    | error e => simp [hbod] at h
    | ok bodies =>
      simp only [hbod] at h
      cases hbrw : decodeRawBorrows c.borrows with
      | error e => simp [hbrw] at h
      | ok borrows =>
        simp only [hbrw] at h
        cases huni : decodeRawUniqs c.uniqs with
        | error e => simp [huni] at h
        | ok uniqs =>
          simp only [huni] at h
          split at h
          · rename_i hbud
            split at h
            · rename_i hchk
              cases h
              have hdec : Own.Plain.Certificate.decodeFull F c.toOwnJson =
                  .ok (bodies, borrows, uniqs) := by
                unfold Own.Plain.Certificate.decodeFull RcRawCert.toOwnJson
                simp only [getArr_arr, str, beq_self_eq_true, ↓reduceIte,
                  decodeRawBodyMap_to_bodyMap? F.ctors _ _ _ _ hbod,
                  decodeRawBorrows_to_borrowMap? hbrw,
                  decodeRawUniqs_to_uniqMap? huni,
                  bind, Except.bind, pure, Except.pure]
              exact Own.Plain.Certificate.admit_of_full_auto hpar hdec hbud hchk
            · cases h
          · cases h
  · cases h

private theorem checkParams_of_all (cfg : Config) (C : Cfg.Program) :
    ∀ (ps : List (Nat × Fir.FunId)),
      (∀ p ∈ ps, Recheck.cfgParams C p.2 ≤ Recheck.maxParams) →
      Recheck.checkParams cfg C ps = .ok ()
  | [], _ => rfl
  | (i, f) :: rest, hall => by
    have hf : Recheck.cfgParams C f ≤ Recheck.maxParams := hall (i, f) (List.mem_cons_self ..)
    have hgt : ¬ Recheck.cfgParams C f > Recheck.maxParams := by omega
    simp only [Recheck.checkParams, hgt, ↓reduceIte]
    exact checkParams_of_all cfg C rest (fun p hp => hall p (List.mem_cons_of_mem _ hp))

private theorem checkParamsRaw_to_checkParams {cfg : Config} {C : Cfg.Program}
    (h : checkParamsRaw C C.exports = true) :
    Recheck.checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f)) = .ok () := by
  apply checkParams_of_all
  intro p hp
  obtain ⟨⟨f, i⟩, hmem, rfl⟩ := List.mem_map.mp hp
  have hf : f ∈ C.exports := by
    have ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    simp only [List.getElem?_zipIdx] at hk
    cases hget : C.exports[k]? with
    | none => rw [hget] at hk; cases hk
    | some g =>
      rw [hget] at hk
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
      rw [← hk.1]
      exact List.mem_of_getElem? hget
  have hall := List.all_eq_true.mp h f hf
  exact of_decide_eq_true hall

private theorem checkSymbols_of_isNone {es : List Xv.Stacking.Export}
    (h : (Recheck.sharedSymbol? es).isNone = true) :
    Recheck.checkSymbols es = .ok () := by
  unfold Recheck.checkSymbols
  cases hs : Recheck.sharedSymbol? es with
  | none => rfl
  | some s => rw [hs] at h; cases h

/-- **Front-half equivalence**: any `Front` produced by `runFrontRaw` is produced
by unified `RcReplay.runFrontUnified` on `c.toCert`. -/
theorem runFrontRaw_to_runFront {cfg : Config} {P : Src.Program} {c : RcRawCert} {f : Front}
    (h : runFrontRaw cfg P c = .ok f) :
    runFrontUnified cfg P c.toCert = .ok f := by
  unfold runFrontRaw at h
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hfront : Recheck.front cfg P c.base with
  | error e => simp [hfront] at h
  | ok sc =>
    obtain ⟨src, checked⟩ := sc
    simp only [hfront] at h
    cases herase : Lam.erase src checked with
    | error e => simp [herase] at h
    | ok ls =>
      obtain ⟨lam, st⟩ := ls
      simp only [herase] at h
      cases hanf : Recheck.anfOf c.base src lam with
      | error e => simp [hanf] at h
      | ok anf =>
        simp only [hanf] at h
        cases hfir : Fir.lowerArr anf with
        | error e => simp [hfir] at h
        | ok rawFir =>
          simp only [hfir] at h
          cases hown : admitRaw (Own.Plain.FirOpt.run rawFir) c with
          | error e => simp [hown] at h
          | ok own =>
            simp only [hown] at h
            cases hgen : Cfg.Rc.generate (Own.Plain.FirOpt.run rawFir) own.bodies with
            | none => simp [hgen] at h
            | some cand₀ =>
              simp only [hgen] at h
              generalize hlay :
                (if (Own.Plain.FirOpt.run rawFir).hasArrPrim then cand₀
                 else Cfg.Rc.Raw.withLayout (Own.Plain.FirOpt.run rawFir) cand₀) = cand at h
              cases hsc : Cfg.Rc.checkScopedProgramAuto (Own.Plain.FirOpt.run rawFir) own.bodies cand
                  own.borrows own.uniqs with
              | false => simp [hsc] at h
              | true =>
                simp only [hsc, ↓reduceIte] at h
                cases hpar : checkParamsRaw cand.base cand.base.exports with
                | false => simp [hpar] at h
                | true =>
                  simp only [hpar, ↓reduceIte] at h
                  cases hlow : Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names }
                      (Own.Plain.FirOpt.run rawFir) own.bodies cand own.borrows own.uniqs with
                  | error e => simp [hlow] at h
                  | ok lowered =>
                    simp only [hlow, Except.ok.injEq] at h
                    subst h
                    unfold runFrontUnified
                    simp only [RcRawCert.toCert, hfront, herase, hanf, hfir,
                      admitRaw_to_admit hown, hgen, hlay, hsc, ↓reduceIte,
                      checkParamsRaw_to_checkParams hpar, hlow,
                      Except.mapError, bind, Except.bind, pure, Except.pure]

/-- **Back-half equivalence**: `backTypedRaw` witnesses the unified `Select.select`,
`Validate.program (f.envUnified ...)`, `Alloc.applyProgram`, and `Backend.lay` steps. -/
theorem backTypedRaw_to_backTyped {cfg : Config} {f : Front} {root : Ixon.Address}
    {c : Recheck.Cert} {xv : Xv.VProgram} {xl : Xv.LProgram}
    {stacked : Xv.Stacking.Stacked} {program : X86.Program}
    {exports : List (String × X86.BlockId)}
    (h : backTypedRaw cfg f root c = .ok (xv, xl, stacked, program, exports)) :
    Xv.Select.select f.lowered.program = .ok xv ∧
    Xv.Validate.program (f.envUnified (Recheck.replayEnv cfg c)) xv c.alloc = .ok () ∧
    Xv.Alloc.applyProgram xv c.alloc = .ok xl ∧
    Backend.lay xl
      { Recheck.backendConfig cfg f.lowered root c with
        reps := f.reps, env := f.envUnified (Recheck.replayEnv cfg c) } =
      .ok (stacked, program, exports) := by
  unfold backTypedRaw at h
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure] at h
  cases hsel : Xv.Select.select f.lowered.program with
  | error e => simp [hsel] at h
  | ok xv' =>
    simp only [hsel] at h
    cases hval : Xv.Validate.program (f.envUnified (Recheck.replayEnv cfg c)) xv' c.alloc with
    | error e => simp [hval] at h
    | ok u =>
      cases u
      simp only [hval] at h
      cases happ : Xv.Alloc.applyProgram xv' c.alloc with
      | error e => simp [happ] at h
      | ok xl' =>
        simp only [happ] at h
        cases hlay : Backend.lay xl'
            { Recheck.backendConfig cfg f.lowered root c with
              reps := f.reps, env := f.envUnified (Recheck.replayEnv cfg c) } with
        | error e => simp [hlay] at h
        | ok triple =>
          obtain ⟨st, pr, ex⟩ := triple
          simp only [hlay, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨rfl, hval, happ, hlay⟩

/-- **Full replay equivalence**: any `RawFull` produced by `runRawFull` matches
unified `RcReplay.runUnified cfg P c.toCert` and its `toRecheckArtifact` matches
`Artifact.toRecheckArtifact c.toCert`. -/
theorem runRawFull_to_run {cfg : Config} {P : Src.Program} {c : RcRawCert} {r : RawFull}
    (h : runRawFull cfg P c = .ok r) :
    runUnified cfg P c.toCert = .ok r.artifact ∧
    r.artifact.toRecheckArtifact c.toCert = .ok r.toRecheckArtifact := by
  unfold runRawFull at h
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hf : runFrontRaw cfg P c with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hb : backTypedRaw
        { cfg with provenance := some (cfg.provenance.getD
            (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) }
        f ((f.src.roots.head?.map (·.1)).getD default) c.base with
    | error e => simp only [hb] at h; cases h
    | ok tuple =>
      obtain ⟨xv, xl, stacked, program, exports⟩ := tuple
      simp only [hb] at h
      cases hsym : (Recheck.sharedSymbol? stacked.exports).isNone with
      | false => simp [hsym] at h
      | true =>
        simp only [hsym, ↓reduceIte] at h
        cases hfin : Backend.finish xl.main stacked program exports
            (cfg.provenance.getD
              (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) with
        | error e => simp [hfin] at h
        | ok backend =>
          simp only [hfin, Except.ok.injEq] at h
          subst h
          obtain ⟨hsel, hval, happ, hlay⟩ := backTypedRaw_to_backTyped hb
          constructor
          · unfold runUnified
            simp only [runFrontRaw_to_runFront hf, Except.mapError, bind, Except.bind, pure, Except.pure]
            simp only [RcRawCert.toCert, hsel, hval, happ, hlay, checkSymbols_of_isNone hsym, hfin]
          · unfold Artifact.toRecheckArtifact RawFull.toRecheckArtifact
            simp only [RcRawCert.toCert, hsel, happ, Except.mapError,
              bind, Except.bind, pure, Except.pure]

/-- **Core bridge theorem**: any `Artifact` produced by `runRaw` is produced by
unified `RcReplay.runUnified` on `c.toCert`. -/
theorem runRaw_to_run {cfg : Config} {P : Src.Program} {c : RcRawCert} {a : Artifact}
    (h : runRaw cfg P c = .ok a) :
    runUnified cfg P c.toCert = .ok a := by
  unfold runRaw at h
  cases hr : runRawFull cfg P c with
  | error e => rw [hr] at h; cases h
  | ok full =>
    rw [hr] at h
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    exact (runRawFull_to_run hr).1

/-- **Contract-honouring bridge**: any `Artifact` accepted by `runRawHonoured` is
accepted by `runUnifiedHonoured` on `c.toCert` and honours all written contracts. -/
theorem runRawHonoured_to_runUnifiedHonoured {cfg : Config} {P : Src.Program} {c : RcRawCert}
    {a : Artifact} (h : runRawHonoured cfg P c = .ok a) :
    runUnifiedHonoured cfg P c.toCert = .ok a := by
  unfold runRawHonoured runRawFullHonoured at h
  simp only [Except.map, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  cases hr : runRawFull cfg P c with
  | error e => simp [hr] at h
  | ok full =>
    simp only [hr] at h
    cases hw : Own.Plain.writtenHonoured
        (Own.Plain.enrichWrittenContractsFrom full.artifact.front.src full.artifact.front.anf full.artifact.front.fir)
        full.artifact.front.own.borrows full.artifact.front.own.uniqs with
    | false => simp [hw] at h
    | true =>
      simp only [hw, ↓reduceIte, Except.ok.injEq] at h
      subst h
      have hwe : Own.Plain.writtenHonouredE
          (Own.Plain.enrichWrittenContractsFrom full.artifact.front.src full.artifact.front.anf full.artifact.front.fir)
          full.artifact.front.own.borrows full.artifact.front.own.uniqs = .ok () := by
        unfold Own.Plain.writtenHonoured at hw
        cases he : Own.Plain.writtenHonouredE
            (Own.Plain.enrichWrittenContractsFrom full.artifact.front.src full.artifact.front.anf full.artifact.front.fir)
            full.artifact.front.own.borrows full.artifact.front.own.uniqs with
        | error _ => simp [he, Except.isOk, Except.toBool] at hw
        | ok u => cases u; rfl
      unfold runUnifiedHonoured
      simp only [(runRawFull_to_run hr).1, hwe, Except.mapError, bind, Except.bind,
        pure, Except.pure]

/-! ## Soundness corollaries for `runRaw` -/

/-- Object refinement for pure algebraic plain-RC replay. -/
theorem runRaw_object_refines {cfg : Config} {P : Src.Program} {c : RcRawCert} {a : Artifact}
    (accepted : runRaw cfg P c = .ok a)
    (driver : X86.Driver) (valid : driver.Ok a.backend.encoded.text.size) :
    Sem.RefinesOn (a.front.Covered c.toCert) a.front.source (a.linked driver) :=
  object_refinesUnified (runRaw_to_run accepted) driver valid

/-- End-to-end soundness, safety, and divergence for pure algebraic plain-RC replay. -/
theorem runRaw_sound {cfg : Config} {P : Src.Program} {c : RcRawCert} {a : Artifact}
    (accepted : runRaw cfg P c = .ok a)
    (driver : X86.Driver) (valid : driver.Ok a.backend.encoded.text.size)
    (input : Nat × List Nat) (covered : a.front.Covered c.toCert input) :
    (∀ clock output, Sem.Lang.run (a.linked driver) input clock = .ok output →
      (∃ sourceClock value,
        Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
          input sourceClock = .ok value ∧
        a.front.view input.1 (Sem.Lang.obs value) = some output) ∨ a.front.GoesWrong input) ∧
    (¬ a.front.GoesWrong input →
      ∀ clock, ¬ (Sem.Lang.run (a.linked driver) input clock).GoesWrong) ∧
    ((∀ clock, Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
        input clock = .timeout) →
      (∀ clock, Sem.Lang.run (a.linked driver) input clock = .timeout) ∨
        ∃ clock resource, Sem.Lang.run (a.linked driver) input clock = .resource resource) :=
  soundUnified (runRaw_to_run accepted) driver valid input covered

/-- Two-site soundness for pure algebraic plain-RC replay. -/
theorem runRaw_sound_at {cfg : Config} {P : Src.Program} {c : RcRawCert} {a : Artifact}
    (accepted : runRaw cfg P c = .ok a)
    (driver : X86.Driver) (valid : driver.Ok a.backend.encoded.text.size)
    (s : X86.Driver.Site) (validAt : (driver.withSite s).Ok a.backend.encoded.text.size)
    (input : Nat × List Nat) (covered : a.front.Covered c.toCert input) :
    (∀ clock output, Sem.Lang.run (a.linkedAt driver s) input clock = .ok output →
      (∃ sourceClock value,
        Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
          input sourceClock = .ok value ∧
        a.front.view input.1 (Sem.Lang.obs value) = some output) ∨ a.front.GoesWrong input) ∧
    (¬ a.front.GoesWrong input →
      ∀ clock, ¬ (Sem.Lang.run (a.linkedAt driver s) input clock).GoesWrong) ∧
    ((∀ clock, Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
        input clock = .timeout) →
      (∀ clock, Sem.Lang.run (a.linkedAt driver s) input clock = .timeout) ∨
        ∃ clock resource, Sem.Lang.run (a.linkedAt driver s) input clock = .resource resource) :=
  soundUnified_at (runRaw_to_run accepted) driver valid s validAt input covered

/-- Captured-work budget bound for pure algebraic plain-RC replay. -/
theorem runRaw_budget {cfg : Config} {P : Src.Program} {c : RcRawCert} {f : Front}
    (accepted : runFrontRaw cfg P c = .ok f) :
    Own.Plain.Certificate.capturedWork f.own.bodies ≤ Own.Plain.Certificate.capturedBudget f.fir :=
  runFrontUnified_budget (runFrontRaw_to_runFront accepted)

/-- Parameter total bound for pure algebraic plain-RC replay. -/
theorem runRaw_paramTotal {cfg : Config} {P : Src.Program} {c : RcRawCert} {f : Front}
    (accepted : runFrontRaw cfg P c = .ok f) :
    Own.Plain.Certificate.paramTotal f.fir ≤ Anf.maxParamTotal :=
  runFrontUnified_paramTotal (runFrontRaw_to_runFront accepted)

/-- Plain standalone executable soundness for pure algebraic plain-RC replay. -/
theorem runRaw_plain_exe_sound {cfg : Config} {P : Src.Program} {c : RcRawCert} {r : RawFull}
    (accepted : runRawFull cfg P c = .ok r)
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build r.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {args : List (List Nat)} (hargs : X86.Exe.Process.ArgsOk args)
    {s₀ : X86.ByteEval.State}
    (hload : X86.Exe.Process.Loaded (X86.Exe.Plain.Certified.checked ce) args s₀)
    {σ : List X86.Exe.Process.Sys} (hσ : X86.Exe.Process.Trace ce.bytes s₀ σ) :
    IxCC.Exe.Plain.PlainExeOutcome
      (IxCC.Exe.Plain.srcPlainEval r.artifact.front.src r.artifact.front.checked r.artifact.front.view)
      (fun ns => r.artifact.front.GoesWrong (0, ns))
      inp.arity inp.result (X86.Exe.fileBase + ce.plan.placement.dataOffset) args σ :=
  have ⟨hrun, hto⟩ := runRawFull_to_run accepted
  IxCC.Exe.Plain.Rc.plain_exe_sound hrun hto hb hargs hload hσ

end IxCC.Recheck.RcReplay
