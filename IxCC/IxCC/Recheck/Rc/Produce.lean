import IxCC.Recheck.Rc.Replay
import IxCC.Recheck.Produce
import IxCC.Own.Plain.Live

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

/-- Result mode traced from `src` through `Key.GKey`. -/
def srcKeyResult (src : Src.Program) : Key.GKey → V3.ResultMode
  | .const c _ | .byName c _ =>
    ((src.decl? c).map (Lam.Erase.lastRes ·.type)).getD .shared
  | .spec g _ | .worker g _ | .lam g _ => srcKeyResult src g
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

/-- Result mode traced from `src` and any parent function in `P`. -/
def progKeyResult (src : Src.Program) (P : Fir.Program) : Key.GKey → V3.ResultMode
  | .spec g _ | .worker g _ | .lam g _ => progKeyResult src P g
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

/-! ### The linear form

`enrichFirContractsList` looks each function's key up in `P.funList` (a list rebuilt and
searched per call, so quadratic in the function count), and merges mode lists index by
index (`getD`, so quadratic in a function's parameters). The forms below build the key
lookup once (`keyIndex`: each key to the first function, in id order, that has it) and merge
in one pass along both lists (`mergeContracts`, `keepContracts`). `enrichFirContracts`,
which policy selection and the canonical map run, is defined through them, with no `csimp`
(the definition is what runs); `Recheck/Rc/Proof/KeyIndex.lean` proves it equal to the list
form. -/

/-- `n` binder modes, the `i`-th `mergeBinderMode (xs.getD i .many) (ys.getD i .many)`, in one
pass along `xs` and `ys` (`mergeContracts_eq`). -/
def mergeContracts : Nat → List V3.BinderMode → List V3.BinderMode →
    List V3.BinderMode
  | 0, _, _ => []
  | n + 1, xs, ys => mergeBinderMode (xs.headD .many) (ys.headD .many) :: mergeContracts n xs.tail ys.tail

/-- `base`'s modes at the positions `keep` marks (`.many` past `base`), in one pass along
both (`keepContracts_eq`). -/
def keepContracts : List Bool → List V3.BinderMode → List V3.BinderMode
  | [], _ => []
  | k :: ks, base =>
    if k then base.headD .many :: keepContracts ks base.tail else keepContracts ks base.tail

/-- A hash of a source head, for `keyHash` (its constant, or its kind alone). -/
def headHash : Src.Head → UInt64
  | .ctor c => mixHash 1 (hash c)
  | .quotMk c => mixHash 2 (hash c)
  | .quotLift c => mixHash 3 (hash c)
  | .recr r => mixHash 4 (hash r)
  | .cases c => mixHash 5 (hash c)
  | .prim _ => 6
  | .word .. => 7
  | .array _ => 8
  | .limb _ => 9

mutual
/-- A structural hash of a constructor key, for `keyIndex` only. -/
def ctorKeyHash : Key.CtorKey → UInt64
  | .src c => mixHash 11 (hash c)
  | .clo f n => mixHash 12 (mixHash (keyHash f) (hash n))
  | .arr => mixHash 13 0
  termination_by structural k => k

/-- A structural hash of a global key, for `keyIndex` only. Keys compare by `DecidableEq`;
every theorem about the index is stated over that equality, and any function of the key is a
lawful hash for it. -/
def keyHash : Key.GKey → UInt64
  | .const c p => mixHash 21 (mixHash (hash c) (hash p))
  | .byName c p => mixHash 22 (mixHash (hash c) (hash p))
  | .recStar c p => mixHash 23 (mixHash (hash c) (hash p))
  | .wrapper h p => mixHash 24 (mixHash (headHash h) (hash p))
  | .spec g args => mixHash 25 (mixHash (keyHash g) (argKeysHash args))
  | .worker g keep => mixHash 26 (mixHash (keyHash g) (hash keep))
  | .lam g path => mixHash 27 (mixHash (keyHash g) (hash path))
  | .dispatch n => mixHash 28 (hash n)
  | .entry g n => mixHash 29 (mixHash (keyHash g) (hash n))
  termination_by structural k => k

/-- A structural hash of a specialisation argument, for `keyIndex` only. -/
def argKeyHash : Key.ArgKey → UInt64
  | .glob g => mixHash 31 (keyHash g)
  | .con c ks => mixHash 32 (mixHash (ctorKeyHash c) (argKeysHash ks))
  | .lit n => mixHash 33 (hash n)
  | .hole i => mixHash 34 (hash i)
  termination_by structural k => k

def argKeysHash : List Key.ArgKey → UInt64
  | [] => 41
  | k :: ks => mixHash (argKeyHash k) (argKeysHash ks)
  termination_by structural ks => ks
end

instance : Hashable Key.GKey := ⟨keyHash⟩

/-- **The key index**: each key of `P`'s functions to the first function, in id order, that
has it (`keyIndex_getElem?`: `P.funList.find?`'s answer). -/
def keyIndex (P : Fir.Program) : Std.HashMap Key.GKey Fir.Fun :=
  P.funList.foldr (fun (_, fd) m => m.insert fd.key fd) ∅

/-- `progKeyContracts` with the function of a key read from `look` (`P.funList.find?` there;
`keyIndex P` on the run path) and the merge in one pass (`progKeyContractsBy_eq`). -/
def progKeyContractsBy (src : Src.Program) (look : Key.GKey → Option Fir.Fun) :
    Key.GKey → List V3.BinderMode
  | .spec g args =>
    let base := progKeyContractsBy src look g
    let holeContracts : List (Nat × V3.BinderMode) :=
      (args.zipIdx).foldl (fun acc (arg, i) =>
        acc ++ argKeyHoles (base.getD i .many) arg) []
    let numHoles := holeContracts.foldl (fun m (h, _) => max m (h + 1)) 0
    (List.range numHoles).map fun h => (holeContracts.lookup h).getD .many
  | .worker g keep => keepContracts keep (progKeyContractsBy src look g)
  | k =>
    let fromSrc := srcKeyContracts src k
    match look k with
    | none => fromSrc
    | some fd => mergeContracts (max fd.contracts.length fromSrc.length) fd.contracts fromSrc

/-- `progKeyResult` with the function of a key read from `look` (`progKeyResultBy_eq`). -/
def progKeyResultBy (src : Src.Program) (look : Key.GKey → Option Fir.Fun) :
    Key.GKey → V3.ResultMode
  | .spec g _ | .worker g _ | .lam g _ => progKeyResultBy src look g
  | k =>
    let fromSrc := srcKeyResult src k
    if !fromSrc.isDefault then fromSrc
    else
      match look k with
      | some fd => fd.result
      | none => .shared

/-- Enrich all functions in `P` with source-level and parent-propagated binder
and result modes from `src` and `P`: the linear form, a key's function read from
`keyIndex P` (built once) and modes merged in one pass. Equal to the list form
`enrichFirContractsList` (`enrichFirContracts_eq_list`). -/
def enrichFirContracts (src : Src.Program) (P : Fir.Program) : Fir.Program :=
  let ix := keyIndex P
  { P with
    funs := P.funs.map fun f =>
      let fromProg := progKeyContractsBy src (ix[·]?) f.key
      let contracts := mergeContracts f.params.length f.contracts fromProg
      let result := if !f.result.isDefault then f.result else progKeyResultBy src (ix[·]?) f.key
      { f with contracts, result } }

/-- Mode-aware canonical `Own.Plain.Program`: enriches `P` with the
`Src` modes from `src` while producing the canonical ownership bodies. -/
def Program.canonicalForSrc (src : Src.Program) (P : Fir.Program) : Program :=
  let enriched := enrichFirContracts src P
  { source := enriched
    bodies := enriched.funs.map fun fd => lowerCode (fd.params.map (·.1)) [] fd.body }

/-- Parameter modes of function `f` in `P` (`.borrow` for borrowed, `.unique` for unique,
`.shared` otherwise). -/
def Program.funParamModes (P : Program) (f : Fir.FunId) : List ParamMode :=
  match P.source.fun? f with
  | none => []
  | some fd =>
    (List.range fd.params.length).map fun i =>
      ParamMode.ofBinderMode (fd.contracts.getD i .many)

/-- Parameter ownership signatures (`Own.PSig`) of function `f` in `P`. -/
def Program.funParamSigs (P : Program) (f : Fir.FunId) : List Own.PSig :=
  match P.source.fun? f with
  | none => []
  | some fd =>
    (fd.params.zipIdx).map fun ((_, rep), i) =>
      PSig.ofBinderMode (fd.contracts.getD i .many) rep

mutual
/-- Whether a body has a primitive on 64-bit words: an operation at width 64, or a conversion
to it. -/
def codeHasWord64 : Fir.Code → Bool
  | .bind _ (.prim (.word w op) _) k => w == .w64 || op == .convert .w64 || codeHasWord64 k
  | .bind _ _ k => codeHasWord64 k
  | .jp _ _ _ b k => codeHasWord64 b || codeHasWord64 k
  | .case _ alts d => altsHaveWord64 alts || optHasWord64 d
  | .jmp .. | .ret _ | .tcall .. | .trap => false
def altsHaveWord64 : List Fir.Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeHasWord64 b || altsHaveWord64 rest
def optHasWord64 : Option Fir.Code → Bool
  | none => false
  | some c => codeHasWord64 c
end

/-- Whether some function of `P` has a primitive on 64-bit words (`codeHasWord64`). -/
def programHasWord64 (P : Fir.Program) : Bool :=
  (List.range P.size).any fun f =>
    match P.fun? f with
    | some fd => codeHasWord64 fd.body
    | none => false

/-- The raw 64-bit layout of `P`'s plain-RC candidate under the liveness placement
(`Live.liveMapFull`, the plain-RC producer's first proposal): `Cfg.Rc.Raw.withLayout`, which the
producer and the replay compute alike. The empty layout when no candidate is generated. A choice
of policy only, trusted for nothing: the replay recomputes the layout and the native lowering
checks it (`Cfg.Rc.Raw.rawOk`). -/
def rawLayout (P : Fir.Program) : Cfg.Rc.RawLayout :=
  match Cfg.Rc.generate P (Live.liveMapFull P).1 with
  | some c => (Cfg.Rc.Raw.withLayout P c).raw
  | none => {}

/-- Whether a raw layout holds a raw register or a raw result. -/
def rawLayoutNonEmpty (L : Cfg.Rc.RawLayout) : Bool :=
  !L.rets.isEmpty || L.vars.toList.any fun e => !e.2.isEmpty

/-- Whether the plain-RC route holds raw 64-bit registers for `P`: `P` has a primitive on 64-bit
words (`programHasWord64`, checked first) and its plain-RC candidate's raw layout is non-empty
(`rawLayout`). -/
def rawWords (P : Fir.Program) : Bool :=
  programHasWord64 P && rawLayoutNonEmpty (rawLayout P)

/-- `pol`, except that a program for which the plain-RC route holds raw 64-bit registers
(`rawWords`) prefers plain RC to zero RC. Zero RC compiles to the immortal backend, where a
64-bit word is a tagged immediate below `2^63` (a word with its top bit set exits
`natOverflow`); plain RC holds it in a raw register. `rawWords` is computed only when `pol` is
`.zeroRc`. -/
def preferRawWords (P : Fir.Program) : RcPolicy → RcPolicy
  | .zeroRc => if P.hasArrPrim || rawWords P then .plainRc else .zeroRc
  | .plainRc => .plainRc

/-- Contract-aware RC policy selection incorporating `src` contracts (`selectRcPolicy` of the
enriched program), preferring plain RC when native array primitives are present (`P.hasArrPrim`)
or when the plain-RC route holds raw 64-bit registers (`preferRawWords`). -/
def selectRcPolicyForSrc (src : Src.Program) (P : Fir.Program) : RcPolicy :=
  preferRawWords P (selectRcPolicy (enrichFirContracts src P))

end IxCC.Own.Plain

namespace IxCC.Recheck.RcReplay

/-- Output of the single-pass front-end + erasure + ANF + FIR producer. -/
structure ProducedFir where
  src : Src.Program
  checked : Src.Relevance.Checked
  lam : Lam.Program
  anf : Anf.Program
  fir : Fir.Program
  rawFir : Fir.Program := fir
  tableCert : Src.Table.TableCert
  relevance : Src.Relevance.Ann
  mid : Anf.Pipeline.Cert
  tableDiags : Array Src.Diag
  tableStats : Src.Table.Stats
  fires : Anf.Walk.Fires
  stages : List (String × Anf.Program)
  /-- The word hints after admission (`Src.Table.wordHints`, stage W1). -/
  wordHints : Array Src.Diag := #[]

/-- Run the front-end (`Table.build`, the kernel annotator, `Recheck.annotation`,
`Src.admit`), `Lam.erase`, `Anf.Pipeline.produce`, the closures step
(`Recheck.closuresOf`) and `Fir.lowerArr` once (identical to `Fir.lower` on all
array-free programs via `Fir.Proof.lowerArr_eq_lower_of_arrFree`). -/
def produceFir (cfg : Config) (inp : Recheck.Input) : Except Err ProducedFir := do
  let P := inp.program
  let (table, tableDiags, tableStats) :=
    Src.Table.build { cfg.table with autoArrays := true } P inp.hints.proposals
  let p0 := { P with table }
  (Src.Table.validate cfg.table p0).mapError fun m => { stage := .table, code := "table.entry", message := m }
  let ann ← (inp.kernel.annotateChecked p0).mapError fun m =>
    { stage := .relevance, code := "relevance-oracle", message := m }
  let (src, checked) ← match Src.Recheck.annotation p0 ann with
    | .ok r => pure r
    | .error (.install m) => throw { stage := .relevance, code := "relevance-S1", message := m }
    | .error (.relevance errs) =>
      throw { stage := .relevance, code := s!"relevance-{(errs[0]?.map (·.rule)).getD "S1"}"
              message := "; ".intercalate (errs.toList.take 8 |>.map (·.render p0)) }
    | .error (.table m) => throw { stage := .table, code := "table.entry", message := m }
  let adm ← match Src.admit src (Recheck.sidecarName inp.hints) cfg.admit with
    | .ok adm => pure adm
    | .error diags =>
      let d := diags[0]?.getD (Src.Diag.of "admit" "rejected")
      throw { Err.ofDiag .admit d with message := "; ".intercalate (diags.toList.map fun d => (splitCode d.render).2) }
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let budgets := Recheck.withAssertedNoInline inp.kernel.rd src cfg.budgets
  let trace ← (Anf.Pipeline.produce budgets lam).mapError fun m =>
    { stage := .anf, code := "anf.produce", message := m }
  -- the closures step, as the replays run it (`Recheck.anfOf`)
  let (anf, stages) ← Recheck.produceClosures src trace
  let rawFir ← (Fir.lowerArr anf).mapError Err.ofFir
  let fir := Own.Plain.FirOpt.run rawFir
  pure { src, checked, lam, anf, fir, rawFir
         tableCert := Src.Table.TableCert.ofTable table
         relevance := ann
         mid := trace.cert
         tableDiags, tableStats, fires := trace.fires, stages
         wordHints := Src.Table.wordHints src adm.reached }

/-- Finish a zero-RC (`ixcc/cert/1`) certificate from an already-produced `ProducedFir`. -/
def finishZeroRcCert (cfg : Config) (front : ProducedFir) : Except Err Recheck.Produced := do
  let C := Cfg.lower (Own.immortal front.rawFir)
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the Phase 1 Rt.lower path requires DR3/DR4 Rt.lowerRep" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let (xv, _) ← (Xv.Select.run lowered.program).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer cfg.env xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts lowered.reps cfg.env).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  -- the certificate as the verifier reads it: its file text, read back (`Recheck.Cert.readBack`)
  let built : Recheck.Cert := { table := front.tableCert, relevance := front.relevance, mid := front.mid,
                                alloc := r.outs, frames := layouts, order, allowRbp := cfg.env.allowRbp }
  let ⟨text, cert, read⟩ ← Recheck.Cert.readBack built
  pure { cert, text, read, tableDiags := front.tableDiags, tableStats := front.tableStats
         fires := front.fires, stages := front.stages, alloc := r.outcomes
         wordHints := front.wordHints }

/-- What single-pass `RcReplay.produceWith` found beside the certificate. -/
structure Produced where
  cert : Cert
  /-- The certificate's file text, which `cert` was read back from (`Cert.readBack`). -/
  text : String
  read : Cert.parse text = .ok cert
  front : ProducedFir
  own : Own.Plain.Program
  alloc : List Xv.Alloc.Outcome

/-- Fast pre-check that an encoded ownership certificate fits within the JSON
text/depth/number limits (`Src.Hints.checkJsonText`), accounting for one enclosing
array level of the `ixcc/rc-cert/2` envelope before lowering to the backend. -/
def ownJsonFitsLimits (ownJson : Lean.Json) : Bool :=
  let text := ownJson.compress
  if text.utf8ByteSize > Src.Hints.maxJsonTextBytes then false
  else
    let scan := Src.Hints.scanJson text
    scan.maxDepth + 1 ≤ Src.Hints.maxJsonDepth &&
      scan.maxDigits ≤ Src.Hints.maxJsonDigits &&
      !scan.expOrFrac

/-- Finish a plain-RC (`ixcc/rc-cert/2`) certificate from an already-produced
`ProducedFir` and a proposed `Own.Plain.Program`, passing through `Certificate.admit`
(`checkOwned`, `capturedWork ≤ Anf.maxCapturedWork`, `paramTotal ≤ Anf.maxParamTotal`),
RC lowering, backend allocation/layout, and `Cert.readBack`. -/
def finishPlainRcWith (cfg : Config) (front : ProducedFir) (own : Own.Plain.Program)
    (encoded? : Option Lean.Json := none) : Except Err Produced := do
  let ownJson := encoded?.getD (Own.Plain.Certificate.encodeWith own.bodies own.borrows)
  let admittedOwn ← (Own.Plain.Certificate.admit front.fir ownJson).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate front.fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := Cfg.Rc.Raw.withLayout front.fir candidate₀
  unless Cfg.Rc.checkScopedProgramAuto front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs candidate.base).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the Phase 1 RC path requires DR3/DR4 Rt.lowerRep" }
  let lowered ← (Cfg.Rc.Public.lowerAuto { names := cfg.names } front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs).mapError
    fun message => { stage := .rt, code := "rc.lower", message }
  let reps : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
    (⟨lowered.runtime, lowered.drop⟩ : Cfg.Rc.Public.Lowered).reps
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := layout.env cfg.env
  let (xv, _) ← (Xv.Select.run lowered.runtime.program).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid
      alloc := allocated.outs, frames, order, allowRbp := cfg.env.allowRbp }
  -- the certificate as the verifier reads it: its file text, read back through `Cert.parse`
  -- (the ownership code was admitted above as a value; the read-back applies the text limits)
  let ⟨text, cert, read⟩ ← Cert.readBack { base, own := ownJson }
  pure { cert, text, read, front, own, alloc := allocated.outcomes }

/-! ## Array-Aware Ownership Placement (`ArrLive`) -/

namespace ArrLive

open IxCC.Own.Plain
open IxCC.Own.Plain.Live (VSet ACode AAlt annotate consume decs applyPrimImm)

/-- Select arguments whose `arrSig` usage equals `target`. -/
def selectArrUse (target : ArgUse) : List ArgUse → List Fir.Arg → List Fir.Arg
  | [], _ | _, [] => []
  | u :: us, a :: as =>
    if u == target then a :: selectArrUse target us as
    else selectArrUse target us as

mutual
/-- Array-aware forward ownership action placement over liveness-annotated `ACode`.
Respects `Own.Plain.arrSig` for `.prim (.arr op)` bindings and matches `Own.Plain.Live.place`
on every non-array node (no borrows, no uniqueness masks, no reset/reuse markers). -/
def placeArr (Δ : Src.NatMap VSet) (owned imm : VSet) : ACode → Code
  | .bind x r k liveK =>
    match r with
    | .proj y _ _ =>
      if imm.contains y then
        .bind x r (placeArr Δ owned (Src.NatSet.insert imm x) k)
      else
        let (owned, incs) :=
          if liveK.contains x then (Src.NatSet.insert owned x, [Action.inc x 1])
          else (owned, [])
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned' := VSet.inter owned liveK
        .bind x r (actionPrefix (incs ++ decs dead) (placeArr Δ owned' imm k))
    | .prim (.arr op) args =>
      let sig := arrSig op
      let consumeArgs := selectArrUse .consume sig.args args
      let readArgs := selectArrUse .read sig.args args
      let keepAfterConsume := VSet.union liveK (VSet.ofVars (argVars readArgs))
      let (incs, ownedAfter) := consume owned imm keepAfterConsume consumeArgs
      let dead := VSet.toSortedVars (VSet.diff ownedAfter liveK)
      let ownedKeep := VSet.inter ownedAfter liveK
      match sig.result with
      | .imm =>
        actionPrefix incs
          (.bind x r (actionPrefix (decs dead)
            (placeArr Δ ownedKeep (Src.NatSet.insert imm x) k)))
      | .fresh _ =>
        let (ownedNext, post) :=
          if liveK.contains x then (Src.NatSet.insert ownedKeep x, decs dead)
          else (ownedKeep, Action.dec x :: decs dead)
        actionPrefix incs (.bind x r (actionPrefix post (placeArr Δ ownedNext imm k)))
      | .borrowed _ =>
        let (ownedNext, post) :=
          if liveK.contains x then (Src.NatSet.insert ownedKeep x, Action.inc x 1 :: decs dead)
          else (ownedKeep, decs dead)
        actionPrefix incs (.bind x r (actionPrefix post (placeArr Δ ownedNext imm k)))
    | .prim op args =>
      let (owned, imm) := applyPrimImm (primImmArgs op args.length) args (owned, imm)
      let imm := Src.NatSet.insert imm x
      let dead := VSet.toSortedVars (VSet.diff owned liveK)
      let owned' := VSet.inter owned liveK
      .bind x r (actionPrefix (decs dead) (placeArr Δ owned' imm k))
    | .arg (.var y) =>
      if imm.contains y then
        .bind x r (placeArr Δ owned (Src.NatSet.insert imm x) k)
      else
        let (incs, owned) := consume owned imm liveK [.var y]
        let (owned, post) :=
          if liveK.contains x then (Src.NatSet.insert owned x, [])
          else (owned, [Action.dec x])
        actionPrefix incs (.bind x r (actionPrefix post (placeArr Δ owned imm k)))
    | .arg _ =>
      .bind x r (placeArr Δ owned (Src.NatSet.insert imm x) k)
    | .ctor c args =>
      if c.arity == 0 then
        .bind x r (placeArr Δ owned (Src.NatSet.insert imm x) k)
      else
        let (incs, owned) := consume owned imm liveK args
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned := VSet.inter owned liveK
        let (owned, post) :=
          if liveK.contains x then (Src.NatSet.insert owned x, [])
          else (owned, [Action.dec x])
        actionPrefix (decs dead ++ incs) (.bind x r (actionPrefix post (placeArr Δ owned imm k)))
    | .call _ args =>
      let (incs, owned) := consume owned imm liveK args
      let dead := VSet.toSortedVars (VSet.diff owned liveK)
      let owned := VSet.inter owned liveK
      let (owned, post) :=
        if liveK.contains x then (Src.NatSet.insert owned x, [])
        else (owned, [Action.dec x])
      actionPrefix (decs dead ++ incs) (.bind x r (actionPrefix post (placeArr Δ owned imm k)))
  | .jp j ps rec body k captured liveBody liveK =>
    let captured := captured.filter (!imm.contains ·)
    let capturedSet := VSet.ofVars captured
    let ownedBody := VSet.addVars capturedSet ps
    let deadBody := VSet.toSortedVars (VSet.diff ownedBody liveBody)
    let ownedBody' := VSet.inter ownedBody liveBody
    let Δbody := if rec then Δ.insert j capturedSet else Δ
    let bodyCode := actionPrefix (decs deadBody) (placeArr Δbody ownedBody' imm body)
    let deadK := VSet.toSortedVars (VSet.diff owned liveK)
    let ownedK := VSet.inter owned liveK
    let kCode := actionPrefix (decs deadK) (placeArr (Δ.insert j capturedSet) ownedK imm k)
    .jp j ps captured rec bodyCode kCode
  | .jmp j args =>
    let keep := Δ.getD j .leaf
    let (incs, owned) := consume owned imm keep args
    let dead := VSet.toSortedVars (VSet.diff owned keep)
    actionPrefix (incs ++ decs dead) (.jmp j args)
  | .case x alts d =>
    .case x (placeArrAlts Δ owned imm alts) (placeArrOpt Δ owned imm d)
  | .ret a =>
    let (incs, owned) := consume owned imm .leaf [a]
    actionPrefix (incs ++ decs (VSet.toSortedVars owned)) (.ret a)
  | .tcall f args =>
    let (incs, owned) := consume owned imm .leaf args
    actionPrefix (incs ++ decs (VSet.toSortedVars owned)) (.tcall f args)
  | .trap => .trap

def placeArrAlts (Δ : Src.NatMap VSet) (owned imm : VSet) : List AAlt → List Alt
  | [] => []
  | .mk key ab lb :: rest =>
    let dead := VSet.toSortedVars (VSet.diff owned lb)
    let owned' := VSet.inter owned lb
    .mk key (actionPrefix (decs dead) (placeArr Δ owned' imm ab)) ::
      placeArrAlts Δ owned imm rest

def placeArrOpt (Δ : Src.NatMap VSet) (owned imm : VSet) : Option (ACode × VSet) → Option Code
  | none => none
  | some (ad, ld) =>
    let dead := VSet.toSortedVars (VSet.diff owned ld)
    let owned' := VSet.inter owned ld
    some (actionPrefix (decs dead) (placeArr Δ owned' imm ad))
end

/-- Place ownership actions on one FIR function body with full `arrSig` support. -/
def placeArrBody (params : List Fir.Var) (body : Fir.Code) : Code :=
  let (ab, lb) := annotate .leaf body
  let owned := VSet.ofVars params
  let dead := VSet.toSortedVars (VSet.diff owned lb)
  let owned' := VSet.inter owned lb
  actionPrefix (decs dead) (placeArr .leaf owned' .leaf ab)

/-- Build a shape-preserving ownership body map for `F` with full `arrSig` support. -/
def placeArrMap (F : Fir.Program) : Src.NatMap Code :=
  F.funs.map fun fd => placeArrBody (fd.params.map (·.1)) fd.body

/-- Select the best admitted array-aware ownership proposal (`liveMapArr` with interprocedural
`@borrowed` + `@unique` + epoch-borrowed `arrGet`, falling back to `liveMapWithArr` and finally
`placeArrMap`). Returns `(bodies, borrows, uniqs, encodedJson)`. -/
def proposeArrOwn (F : Fir.Program) :
    Src.NatMap Code × BorrowSigs × UniqSigs × Lean.Json :=
  let (bodies, borrows, uniqs) := Own.Plain.Live.liveMapArr F
  let j := Own.Plain.Certificate.encodeFull F bodies borrows uniqs
  if (Own.Plain.Certificate.admit F j).isOk then (bodies, borrows, uniqs, j)
  else
    let (bBodies, bBorrows) := Own.Plain.Live.liveMapWithArr F
    let jb := Own.Plain.Certificate.encodeWith bBodies bBorrows
    if (Own.Plain.Certificate.admit F jb).isOk then (bBodies, bBorrows, .leaf, jb)
    else
      let pBodies := placeArrMap F
      (pBodies, .leaf, .leaf, Own.Plain.Certificate.encode pBodies)

end ArrLive

private def finishPlainRcArrayWith (cfg : Config) (front : ProducedFir)
    (own : Own.Plain.Program) (ownJson : Lean.Json)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Produced := do
  (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork own.bodies).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  unless ownJsonFitsLimits ownJson do
    throw { stage := .cert, code := "cert.parse",
            message := "array ownership exceeds certificate text/depth limits" }
  let admittedOwn ← (Own.Plain.Certificate.admit front.fir ownJson).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate := Cfg.Rc.generate front.fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  unless Cfg.Rc.checkScopedProgram front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  let lowered ← (Cfg.Rc.Public.lowerUnified { names := cfg.names } front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs ll).mapError
    fun message => { stage := .rt, code := "rc.lower", message }
  let reps : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
    (⟨lowered.runtime, lowered.drop⟩ : Cfg.Rc.Public.Lowered).reps
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := layout.arrEnv cfg.env
  let (xv, _) ← (Xv.Select.run lowered.runtime.program).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid
      alloc := allocated.outs, frames, order, allowRbp := cfg.env.allowRbp }
  let ⟨text, cert, read⟩ ← Cert.readBack { base, own := ownJson }
  pure { cert, text, read, front, own, alloc := allocated.outcomes }

private def finishPlainRcArrayCert (cfg : Config) (front : ProducedFir)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Produced := do
  (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  unless Own.Plain.programDomain front.fir && Own.Plain.checkBoolPins front.fir do
    throw { stage := .cert, code := "own.plain",
            message := "own.cert.check: ownership proposal or source domain refused" }
  let enriched := Own.Plain.enrichFirContracts front.src front.fir
  let (arrBodies, arrBorrows, arrUniqs) := Own.Plain.Live.liveMapArr front.fir
  let fullOwn : Own.Plain.Program :=
    { source := enriched, bodies := arrBodies, borrows := arrBorrows, uniqs := arrUniqs }
  let fullJson := Own.Plain.Certificate.encodeFull front.fir arrBodies arrBorrows arrUniqs
  match finishPlainRcArrayWith cfg front fullOwn fullJson ll with
  | .ok produced => pure produced
  | .error _ =>
    let (bBodies, bBorrows) := Own.Plain.Live.liveMapWithArr front.fir
    let borrowOwn : Own.Plain.Program := { source := enriched, bodies := bBodies, borrows := bBorrows }
    let borrowJson := Own.Plain.Certificate.encodeWith bBodies bBorrows
    match finishPlainRcArrayWith cfg front borrowOwn borrowJson ll with
    | .ok produced => pure produced
    | .error _ =>
      let bodies := ArrLive.placeArrMap front.fir
      let arrOwn : Own.Plain.Program := { source := enriched, bodies }
      finishPlainRcArrayWith cfg front arrOwn (Own.Plain.Certificate.encode bodies) ll

/-- Static RC operation counts across an ownership-annotated program, used by
`preferDeepOverFull` to gate deep-uniqueness ownership against standard FBIP. -/
structure RcOpCounts where
  incs : Nat := 0
  decs : Nat := 0
  dynResets : Nat := 0
  uniqResets : Nat := 0
  dynReuses : Nat := 0
  uniqReuses : Nat := 0
  deriving Repr, DecidableEq

def RcOpCounts.add (a b : RcOpCounts) : RcOpCounts :=
  { incs := a.incs + b.incs
    decs := a.decs + b.decs
    dynResets := a.dynResets + b.dynResets
    uniqResets := a.uniqResets + b.uniqResets
    dynReuses := a.dynReuses + b.dynReuses
    uniqReuses := a.uniqReuses + b.uniqReuses }

mutual
def countCodeRcOps : Own.Plain.Code → RcOpCounts
  | .act (.inc _ n) k => RcOpCounts.add { incs := n } (countCodeRcOps k)
  | .act (.dec _) k => RcOpCounts.add { decs := 1 } (countCodeRcOps k)
  | .bind _ _ k | .dropSlot _ k | .ensureUnique _ _ k => countCodeRcOps k
  | .reset _ _ _ _ u k =>
    RcOpCounts.add (if u then { uniqResets := 1 } else { dynResets := 1 }) (countCodeRcOps k)
  | .reuse _ _ _ _ u k =>
    RcOpCounts.add (if u then { uniqReuses := 1 } else { dynReuses := 1 }) (countCodeRcOps k)
  | .jp _ _ _ _ b k => RcOpCounts.add (countCodeRcOps b) (countCodeRcOps k)
  | .case _ alts d =>
    RcOpCounts.add (countAltsRcOps alts) (match d with | some c => countCodeRcOps c | none => {})
  | .jmp .. | .ret .. | .tcall .. | .trap => {}

def countAltsRcOps : List Own.Plain.Alt → RcOpCounts
  | [] => {}
  | .mk _ b :: rest => RcOpCounts.add (countCodeRcOps b) (countAltsRcOps rest)
end

def RcOpCounts.ofMap : Src.NatMap Own.Plain.Code → RcOpCounts
  | .leaf => {}
  | .node v z o =>
    let mv := match v with | some c => countCodeRcOps c | none => {}
    RcOpCounts.add mv (RcOpCounts.add (ofMap z) (ofMap o))

/-- Cost gate choosing between the deep-uniqueness ownership proposal (`deepBodies`) and
the standard borrow/FBIP proposal (`fullBodies`). Picks `deep` only when it Pareto-dominates
`full` on static RC operations: no increase in `inc`, `dec`, or dynamic `reset`/`reuse`
counts, and at least one strict reduction in dynamic RC ops or strict increase in
statically-unique `reset`/`reuse` ops. -/
def preferDeepOverFull (deepBodies fullBodies : Src.NatMap Own.Plain.Code) : Bool :=
  let d := RcOpCounts.ofMap deepBodies
  let f := RcOpCounts.ofMap fullBodies
  let dDyn := d.dynResets + d.dynReuses
  let fDyn := f.dynResets + f.dynReuses
  let dUniq := d.uniqResets + d.uniqReuses
  let fUniq := f.uniqResets + f.uniqReuses
  d.incs ≤ f.incs &&
    d.decs ≤ f.decs &&
    dDyn ≤ fDyn &&
    (dDyn < fDyn || d.incs < f.incs || d.decs < f.decs || dUniq > fUniq)

/-- Finish a plain-RC (`ixcc/rc-cert/2`) certificate directly from an already-produced
`ProducedFir` (unified 12/12 array-aware dispatch: array-using programs lower through
`Own.Plain.Live.liveMapArr` + `Cfg.Rc.Public.lowerUnified`, while array-free programs follow
the exact byte-identical liveness/FBIP path). -/
def finishPlainRcCert (cfg : Config) (front : ProducedFir) : Except Err Produced := do
  if front.fir.hasArrPrim then
    finishPlainRcArrayCert cfg front
  else
  (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  unless Own.Plain.programDomain front.fir && Own.Plain.checkBoolPins front.fir do
    throw { stage := .cert, code := "own.plain",
            message := "own.cert.check: ownership proposal or source domain refused" }
  let enriched := Own.Plain.enrichFirContracts front.src front.fir
  let (deepBodies, deepBorrows, deepUniqs, _, _, _) := Own.Plain.Live.liveMapDeep front.fir
  let (fbipBodies, fbipBorrows, fbipUniqs) := Own.Plain.Live.liveMapFull front.fir
  let deepAttempt : Except Err Produced := do
    unless preferDeepOverFull deepBodies fbipBodies do
      throw { stage := .cert, code := "own.plain",
              message := "deep-unique FBIP did not improve static RC cost over standard FBIP" }
    let deepOwn : Own.Plain.Program :=
      { source := enriched, bodies := deepBodies, borrows := deepBorrows, uniqs := deepUniqs }
    (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork deepOwn.bodies).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    let ownJson := Own.Plain.Certificate.encodeFull front.fir deepOwn.bodies deepOwn.borrows deepOwn.uniqs
    unless ownJsonFitsLimits ownJson do
      throw { stage := .cert, code := "cert.parse",
              message := "deep-unique FBIP ownership exceeds certificate text/depth limits" }
    finishPlainRcWith cfg front deepOwn (some ownJson)
  match deepAttempt with
  | .ok produced => pure produced
  | .error _ =>
  let fbipOwn : Own.Plain.Program :=
    { source := enriched, bodies := fbipBodies, borrows := fbipBorrows, uniqs := fbipUniqs }
  let fbipAttempt : Except Err Produced := do
    (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork fbipOwn.bodies).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    let ownJson := Own.Plain.Certificate.encodeFull front.fir fbipOwn.bodies fbipOwn.borrows fbipOwn.uniqs
    unless ownJsonFitsLimits ownJson do
      throw { stage := .cert, code := "cert.parse",
              message := "FBIP ownership exceeds certificate text/depth limits" }
    finishPlainRcWith cfg front fbipOwn (some ownJson)
  match fbipAttempt with
  | .ok produced => pure produced
  | .error _ =>
    let (borrowBodies, borrows) := Own.Plain.Live.liveMapWith front.fir
    let borrowOwn : Own.Plain.Program := { source := enriched, bodies := borrowBodies, borrows }
    let borrowAttempt : Except Err Produced := do
      (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork borrowOwn.bodies).mapError fun message =>
        { stage := .cert, code := "own.plain", message }
      let ownJson := Own.Plain.Certificate.encodeWith borrowOwn.bodies borrowOwn.borrows
      unless ownJsonFitsLimits ownJson do
        throw { stage := .cert, code := "cert.parse",
                message := "borrowed liveness ownership exceeds certificate text/depth limits" }
      finishPlainRcWith cfg front borrowOwn (some ownJson)
    match borrowAttempt with
    | .ok produced => pure produced
    | .error _ =>
      let liveOwn : Own.Plain.Program :=
        { source := enriched, bodies := Own.Plain.Live.liveMap front.fir }
      let liveAttempt : Except Err Produced := do
        (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork liveOwn.bodies).mapError fun message =>
          { stage := .cert, code := "own.plain", message }
        let ownJson := Own.Plain.Certificate.encode liveOwn.bodies
        unless ownJsonFitsLimits ownJson do
          throw { stage := .cert, code := "cert.parse",
                  message := "liveness ownership exceeds certificate text/depth limits" }
        finishPlainRcWith cfg front liveOwn (some ownJson)
      match liveAttempt with
      | .ok produced => pure produced
      | .error _ =>
        let canonicalOwn : Own.Plain.Program :=
          { source := enriched
            bodies := enriched.funs.map fun fd => Own.Plain.lowerCode (fd.params.map (·.1)) [] fd.body }
        (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork canonicalOwn.bodies).mapError fun message =>
          { stage := .cert, code := "own.plain", message }
        let ownJson := Own.Plain.Certificate.encode canonicalOwn.bodies
        unless ownJsonFitsLimits ownJson do
          throw { stage := .cert, code := "cert.parse",
                  message := "canonical ownership exceeds certificate text/depth limits" }
        finishPlainRcWith cfg front canonicalOwn (some ownJson)

/-- Single-pass RC certificate producer with allocation outcomes and contract-aware
`Own.Plain.Program`. -/
def produceWith (cfg : Config) (input : Recheck.Input) : Except Err Produced := do
  let cfg := cfg.forInput input
  let front ← produceFir cfg input
  finishPlainRcCert cfg front

/-- Single-pass contract-aware RC producer, recheck runner, and Ixon v5 `DefAsserts` check. -/
def produce (cfg : Config) (input : Recheck.Input) : Except Err (Cert × Artifact) := do
  let cfg := cfg.forInput input
  let p ← produceWith cfg input
  let artifact ← DefAsserts.runRcWithReading cfg input.program input.kernel.rd p.cert
  return (p.cert, artifact)

/-- Select the RC policy (`.zeroRc` vs `.plainRc`) for `input` after running the
front-end + ANF + FIR producer once. -/
def selectPolicy (cfg : Config) (input : Recheck.Input) : Except Err Own.Plain.RcPolicy := do
  let cfg := cfg.forInput input
  let front ← produceFir cfg input
  return Own.Plain.selectRcPolicyForSrc front.src front.fir

/-- Result of automatic policy-aware compilation (`produceAuto`): the policy it
compiled under, with that policy's certificate and rechecked artifact. -/
inductive AutoCompiled where
  | zeroRc (cert : Recheck.Cert) (artifact : Recheck.Artifact) (alloc : List Xv.Alloc.Outcome)
  | plainRc (cert : Cert) (artifact : Artifact) (alloc : List Xv.Alloc.Outcome)
  /-- The immortal fallback: `selectRcPolicyForSrc` chose plain RC, but the
  plain-RC certificate could not be produced or its replay refused it
  (`reason`), so the program was compiled under the immortal policy
  (`Recheck.run`, an `ixcc/cert/1` certificate). -/
  | immortal (cert : Recheck.Cert) (artifact : Recheck.Artifact) (alloc : List Xv.Alloc.Outcome)
      (reason : Err)

/-- The immortal-backend certificate for an already-produced front end, its
recheck (`Recheck.run`), and decoded Ixon v5 `DefAsserts` enforcement. -/
def produceImmortal (cfg : Config) (input : Recheck.Input) (front : ProducedFir) :
    Except Err (Recheck.Produced × Recheck.Artifact) := do
  let p ← finishZeroRcCert cfg front
  let artifact ← DefAsserts.runWithReading cfg input.program input.kernel.rd p.cert
  return (p, artifact)

/-- The plain-RC certificate for an already-produced front end, its replay
(`RcReplay.run`), and decoded Ixon v5 `DefAsserts` enforcement. -/
def producePlain (cfg : Config) (input : Recheck.Input) (front : ProducedFir) :
    Except Err (Produced × Artifact) := do
  let p ← finishPlainRcCert cfg front
  let artifact ← DefAsserts.runRcWithReading cfg input.program input.kernel.rd p.cert
  return (p, artifact)

/-- Automatically select `.zeroRc` or `.plainRc` from `Own.Plain.selectRcPolicyForSrc`
in a single front-end pass, then produce and recheck the selected certificate.
When plain RC is selected but its certificate cannot be produced or is refused
by its replay (for example a contract-annotated program outside
`Own.Plain.programDomain`), fall back to the immortal policy (`.immortal`,
carrying the plain-RC refusal). -/
def produceAuto (cfg : Config) (input : Recheck.Input) : Except Err AutoCompiled := do
  let cfg := cfg.forInput input
  let front ← produceFir cfg input
  match Own.Plain.selectRcPolicyForSrc front.src front.fir with
  | .zeroRc =>
    let (p, artifact) ← produceImmortal cfg input front
    return .zeroRc p.cert artifact p.alloc
  | .plainRc =>
    match producePlain cfg input front with
    | .ok (p, artifact) => return .plainRc p.cert artifact p.alloc
    | .error reason =>
      if reason.code.startsWith "assert." then
        throw reason
      let (p, artifact) ← produceImmortal cfg input front
      return .immortal p.cert artifact p.alloc reason

/-- Policy-aware compiler from raw closure bytes and sidecar JSON. -/
def compileAuto (cfg : Config) (bytes : ByteArray) (equations : Lean.Json)
    (roots : List String := []) : Except Err AutoCompiled := do
  produceAuto cfg (← Recheck.ingress bytes equations roots)

/-- Project an `RcReplay.Artifact` to `Recheck.Artifact` for CLI reporting (`--dump-ir`,
`--signatures`, `--stats`). -/
def Artifact.toRecheckArtifact (c : Cert) (a : Artifact) : Except Err Recheck.Artifact := do
  let xv ← (Xv.Select.select a.front.lowered.program).mapError Err.ofSelect
  let xl ← (Xv.Alloc.applyProgram xv c.base.alloc).mapError fun message =>
    { stage := .alloc, code := "alloc.apply", message }
  return {
    src := a.front.src
    checked := a.front.checked
    lam := a.front.lam
    anf := a.front.anf
    fir := a.front.fir
    own := Own.immortal a.front.fir
    cfg := a.front.cfg.base
    lowered := a.front.lowered
    xv
    xl
    backend := a.backend
    roots := a.roots }

/-! ## Certified RC Array Producers (`produceArrFir`, `produceFirUnified`, `produceUnified`) -/

/-- Produce and independently recheck a certified RC certificate and ELF artifact directly from
a `Fir.Program` (handling both array-using and array-free FIR programs via
`Cfg.Rc.Public.lowerUnified`). -/
def produceArrFir (cfg : Config) (fir : Fir.Program)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err (ArrFirCert × ArrFirArtifact) := do
  let ownJson :=
    if fir.hasArrPrim then
      (ArrLive.proposeArrOwn fir).2.2.2
    else
      let (bodies, borrows, uniqs) := Own.Plain.Live.liveMapFull fir
      Own.Plain.Certificate.encodeFull fir bodies borrows uniqs
  let front ← runArrFirFront cfg fir ownJson ll
  let rcEnv := front.env cfg.env
  let (xv, _) ← (Xv.Select.run front.lowered.program).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames front.reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let cert : ArrFirCert := { own := ownJson, alloc := allocated.outs, frames, order }
  let artifact ← runArrFir cfg fir cert ll
  return (cert, artifact)

/-- Produce and independently recheck a certified RC certificate and ELF artifact directly from
an `Anf.Program` via `Fir.lowerArr` → `Own.Plain.Sink.run` → `produceArrFir` (`runArrFir`). -/
def produceArrAnf (cfg : Config) (anf : Anf.Program)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err (Fir.Program × ArrFirCert × ArrFirArtifact) := do
  let rawFir ← (Fir.lowerArr anf).mapError Err.ofFir
  let fir := Own.Plain.FirOpt.run rawFir
  let (cert, artifact) ← produceArrFir cfg fir ll
  return (fir, cert, artifact)

/-- Unified front-end producer using `Fir.lowerArr` (identical to `produceFir`). -/
def produceFirUnified (cfg : Config) (inp : Recheck.Input) : Except Err ProducedFir :=
  produceFir cfg inp

/-- Unified plain-RC certificate finisher: dispatches array-free programs identically to
`finishPlainRcCert` (100% byte-identical), and uses `ArrLive.placeArrMap` +
`Cfg.Rc.Public.lowerUnified` on array-using programs. -/
def finishPlainRcUnifiedCert (cfg : Config) (front : ProducedFir)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Produced :=
  if front.fir.hasArrPrim then finishPlainRcArrayCert cfg front ll
  else finishPlainRcCert cfg front

/-- Unified source-level RC producer and rechecker (`runUnified`).
Identical to `produce` on all array-free programs. -/
def produceUnified (cfg : Config) (input : Recheck.Input)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err (Cert × Artifact) := do
  let cfg := cfg.forInput input
  let front ← produceFirUnified cfg input
  let p ← finishPlainRcUnifiedCert cfg front ll
  let artifact ← runUnified cfg input.program p.cert ll
  return (p.cert, artifact)

/-- Produce and admit a contract-honouring ownership proposal (`admitContractHonoured`, O1 / DO-25)
for an already-produced `ProducedFir`, enriching `front.fir` with written modes from `front.src`
and verifying every written `@borrowed` and `@unique` contract. Returns the admitted
`Own.Plain.Program` and its encoded ownership certificate JSON. -/
def produceContractOwn (front : ProducedFir) : Except Err (Own.Plain.Program × Lean.Json) := do
  let enriched := Own.Plain.enrichFirContracts front.src front.fir
  (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal enriched).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let (bodies, borrows, uniqs) :=
    if enriched.hasArrPrim then Own.Plain.Live.liveMapArr enriched
    else Own.Plain.Live.liveMapFull enriched
  let ownJson := Own.Plain.Certificate.encodeFull enriched bodies borrows uniqs
  match Own.Plain.Certificate.admitContractHonoured enriched ownJson with
  | .ok admitted => pure (admitted, ownJson)
  | .error e =>
    let (bBodies, bBorrows) :=
      if enriched.hasArrPrim then Own.Plain.Live.liveMapWithArr enriched
      else Own.Plain.Live.liveMapWith enriched
    let bJson := Own.Plain.Certificate.encodeWith bBodies bBorrows
    match Own.Plain.Certificate.admitContractHonoured enriched bJson with
    | .ok admitted => pure (admitted, bJson)
    | .error _ => throw { stage := .cert, code := "own.plain", message := e }

/-- Produce and check a contract-honouring deep-uniqueness ownership proposal (`liveMapDeep` +
`checkDeepOwnedHonoured`, O1 + O2) for `front`. -/
def produceDeepContractOwn (front : ProducedFir) :
    Except Err (Own.Plain.Program × Own.Plain.DunSigs ×
      Src.NatMap Own.Plain.JUniq × Src.NatMap Own.Plain.JDun) := do
  let enriched := Own.Plain.enrichFirContracts front.src front.fir
  let (bodies, borrows, uniqs, duns, jUniqsMap, jDunsMap) := Own.Plain.Live.liveMapDeep enriched
  unless Own.Plain.checkDeepOwnedHonoured enriched bodies borrows uniqs duns jUniqsMap jDunsMap do
    match Own.Plain.writtenHonouredE enriched borrows uniqs with
    | .error e => throw { stage := .cert, code := "own.plain", message := s!"own.cert.check: {e}" }
    | .ok () =>
      throw { stage := .cert, code := "own.plain",
              message := "own.cert.check: deep-uniqueness ownership proposal refused" }
  return ({ source := enriched, bodies, borrows, uniqs }, duns, jUniqsMap, jDunsMap)

end IxCC.Recheck.RcReplay
