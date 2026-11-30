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
  | .zeroRc => if rawWords P then .plainRc else .zeroRc
  | .plainRc => .plainRc

/-- Contract-aware RC policy selection incorporating `src` contracts (`selectRcPolicy` of the
enriched program), preferring plain RC when the plain-RC route holds raw 64-bit registers
(`preferRawWords`). -/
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

/-! ## Stage runners

The producer below is written once over a *stage runner*: how it runs each of its pure
stages. `Stages.pure` evaluates the stage, so the producer is the pure function
(`produceFir`, `finishPlainRcCert`, …); the command line's timed runner
(`IxCC.Compile.Timed`, `IXCC_STAGE_TIMES`) also reports each stage's wall time and the
sizes the producer notes. A stage's value is the result under every runner. -/

/-- How the producer runs a pure stage (`run label x`: the value of `x ()`) and where its
size notes go (`note`). -/
structure Stages (m : Type → Type) where
  run : {α : Type} → String → (Unit → Except Err α) → m α
  note : (Unit → String) → m Unit

/-- The pure stage runner: each stage is evaluated, and notes are dropped. -/
@[inline] def Stages.pure : Stages (Except Err) where
  run _ x := x ()
  note _ := .ok ()

/-- A summary of a Fir program's size for the stage notes. -/
def firSizeNote (P : Fir.Program) : String :=
  let sizes := P.funList.map (·.2.body.size)
  s!"Fir: {P.size} functions, {sizes.foldl (· + ·) 0} nodes, largest {sizes.foldl max 0}"

/-- A summary of an Xv program's size for the stage notes. -/
def xvSizeNote (xv : Xv.VProgram) : String :=
  let blocks := xv.funcs.foldl (fun n f => n + f.blocks.size) 0
  let insts := xv.funcs.foldl (fun n f => n + f.blocks.foldl (fun m b => m + b.body.size + 1) 0) 0
  let widest := xv.funcs.foldl (fun n f => max n f.blocks.size) 0
  let longest := xv.funcs.foldl (fun n f => max n (f.blocks.foldl (fun m b => m + b.body.size + 1) 0)) 0
  s!"Xv: {xv.funcs.size} functions, {blocks} blocks, {insts} instructions; \
    at most {widest} blocks and {longest} instructions in a function"

section
variable {m : Type → Type} [Monad m] [MonadExceptOf Err m]

/-- `produceFir` over a stage runner. -/
def produceFirM (S : Stages m) (cfg : Config) (inp : Recheck.Input) : m ProducedFir := do
  let P := inp.program
  let (table, tableDiags, tableStats) ← S.run "front: table.build" fun _ =>
    .ok (Src.Table.build cfg.table P inp.hints.proposals)
  let p0 := { P with table }
  S.run "front: table.validate" fun _ =>
    (Src.Table.validate cfg.table p0).mapError fun msg => { stage := .table, code := "table.entry", message := msg }
  let ann ← S.run "front: annotate" fun _ => (inp.kernel.annotateChecked p0).mapError fun msg =>
    { stage := .relevance, code := "relevance-oracle", message := msg }
  let (src, checked) ← S.run "front: annotation" fun _ => match Src.Recheck.annotation p0 ann with
    | .ok r => .ok r
    | .error (.install msg) => .error { stage := .relevance, code := "relevance-S1", message := msg }
    | .error (.relevance errs) =>
      .error { stage := .relevance, code := s!"relevance-{(errs[0]?.map (·.rule)).getD "S1"}"
               message := "; ".intercalate (errs.toList.take 8 |>.map (·.render p0)) }
    | .error (.table msg) => .error { stage := .table, code := "table.entry", message := msg }
  let adm ← S.run "front: admit" fun _ => match Src.admit src (Recheck.sidecarName inp.hints) cfg.admit with
    | .ok adm => .ok adm
    | .error diags =>
      let d := diags[0]?.getD (Src.Diag.of "admit" "rejected")
      .error { Err.ofDiag .admit d with message := "; ".intercalate (diags.toList.map fun d => (splitCode d.render).2) }
  let (lam, _) ← S.run "front: erase" fun _ => (Lam.erase src checked).mapError Err.ofErase
  let budgets := Recheck.withAssertedNoInline inp.kernel.rd src cfg.budgets
  let trace ← S.run "front: anf.produce" fun _ => (Anf.Pipeline.produce budgets lam).mapError fun msg =>
    { stage := .anf, code := "anf.produce", message := msg }
  -- the closures step, as the replays run it (`Recheck.anfOf`)
  let (anf, stages) ← S.run "front: closures" fun _ => Recheck.produceClosures src trace
  let rawFir ← S.run "front: fir.lower" fun _ => (Fir.lower anf).mapError Err.ofFir
  let fir ← S.run "front: sink" fun _ => .ok (Own.Plain.Sink.run rawFir)
  S.note fun _ => firSizeNote fir
  pure { src, checked, lam, anf, fir, rawFir
         tableCert := Src.Table.TableCert.ofTable table
         relevance := ann
         mid := trace.cert
         tableDiags, tableStats, fires := trace.fires, stages
         wordHints := Src.Table.wordHints src adm.reached }

end

/-- Run the front-end (`Table.build`, the kernel annotator, `Recheck.annotation`,
`Src.admit`), `Lam.erase`, `Anf.Pipeline.produce`, the closures step
(`Recheck.closuresOf`) and `Fir.lower` once. -/
def produceFir (cfg : Config) (inp : Recheck.Input) : Except Err ProducedFir :=
  produceFirM Stages.pure cfg inp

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
                                alloc := r.outs, frames := layouts, order }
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
array level of the `ixcc/rc-cert/2` envelope before lowering to the backend. It checks the
text `Cert.toText` writes: the ownership code flat when it nests deeper than
`JsonFlat.flatAbove` (`JsonFlat.compact`), which the reader reads back
(`RcReplay.ownJsonDepth`; the ownership decoder, `own.admit`, bounds the code's own depth). -/
def ownJsonFitsLimits (ownJson : Lean.Json) : Bool :=
  let text := (JsonFlat.compact ownJson).compress
  if text.utf8ByteSize > Src.Hints.maxJsonTextBytes then false
  else
    let scan := Src.Hints.scanJson text
    scan.maxDepth + 1 ≤ Src.Hints.maxJsonDepth &&
      scan.maxDigits ≤ Src.Hints.maxJsonDigits &&
      !scan.expOrFrac

/-- A size note on an ownership certificate: its nested text and nesting depth. -/
def ownJsonNote (ownJson : Lean.Json) : String :=
  let text := ownJson.compress
  s!"ownership certificate: {text.utf8ByteSize} bytes, nested {(Src.Hints.scanJson text).maxDepth} deep"

section
variable {m : Type → Type} [Monad m] [MonadExceptOf Err m]

/-- `finishPlainRcWith` over a stage runner, its stages labelled `pre: …`. -/
def finishPlainRcWithM (S : Stages m) (pre : String) (cfg : Config) (front : ProducedFir)
    (own : Own.Plain.Program) (encoded? : Option Lean.Json := none) : m Produced := do
  let ownJson ← S.run s!"{pre}: own.encode" fun _ =>
    .ok (encoded?.getD (Own.Plain.Certificate.encodeWith own.bodies own.borrows))
  S.note fun _ => ownJsonNote ownJson
  -- the text limits the read-back applies, checked before the back end runs
  S.run s!"{pre}: own.limits" fun _ =>
    if ownJsonFitsLimits ownJson then .ok ()
    else .error { stage := .cert, code := "cert.parse",
                  message := s!"{pre} ownership exceeds certificate text/depth limits" }
  let admittedOwn ← S.run s!"{pre}: own.admit" fun _ =>
    (Own.Plain.Certificate.admit front.fir ownJson).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
  let candidate₀ ← S.run s!"{pre}: rc.generate" fun _ =>
    match Cfg.Rc.generate front.fir admittedOwn.bodies with
    | some c => .ok c
    | none => .error { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate ← S.run s!"{pre}: rc.raw" fun _ => .ok (Cfg.Rc.Raw.withLayout front.fir candidate₀)
  S.run s!"{pre}: rc.scope" fun _ =>
    if Cfg.Rc.checkScopedProgram front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs then
      .ok ()
    else .error { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  S.run s!"{pre}: checkParams" fun _ =>
    Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  S.run s!"{pre}: rt.strings" fun _ =>
    if !(Rt.lowerStrs candidate.base).isEmpty then
      .error { stage := .rt, code := "rt.string",
               message := "surviving string literal on the Phase 1 RC path requires DR3/DR4 Rt.lowerRep" }
    else .ok ()
  let lowered ← S.run s!"{pre}: rc.lower" fun _ =>
    (Cfg.Rc.Public.lower { names := cfg.names } front.fir admittedOwn.bodies candidate admittedOwn.borrows
      admittedOwn.uniqs).mapError fun message => { stage := .rt, code := "rc.lower", message }
  let reps : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
    (⟨lowered.runtime, lowered.drop⟩ : Cfg.Rc.Public.Lowered).reps
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := layout.env cfg.env
  let (xv, _) ← S.run s!"{pre}: select" fun _ => (Xv.Select.run lowered.runtime.program).mapError Err.ofSelect
  S.note fun _ => xvSizeNote xv
  let allocated ← S.run s!"{pre}: alloc" fun _ => (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames ← S.run s!"{pre}: stacking.produce" fun _ => .ok (Xv.Stacking.produce allocated.program)
  let stacked ← S.run s!"{pre}: stacking.run" fun _ =>
    (Xv.Stacking.run allocated.program frames reps rcEnv).mapError (Err.ofBackend ∘ .stacking)
  let tunnelled ← S.run s!"{pre}: tunnel" fun _ => .ok (X86.Layout.tunnel stacked.program)
  let order ← S.run s!"{pre}: order.produce" fun _ => .ok (X86.Layout.Order.produce tunnelled stacked.shape)
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid
      alloc := allocated.outs, frames, order }
  -- the certificate as the verifier reads it: its file text, read back through `Cert.parse`
  -- (the ownership code was admitted above as a value; the read-back applies the text limits)
  let ⟨text, cert, read⟩ ← S.run s!"{pre}: cert.readBack" fun _ => Cert.readBack { base, own := ownJson }
  S.note fun _ => s!"certificate: {text.utf8ByteSize} bytes"
  pure { cert, text, read, front, own, alloc := allocated.outcomes }

end

/-- Finish a plain-RC (`ixcc/rc-cert/2`) certificate from an already-produced
`ProducedFir` and a proposed `Own.Plain.Program`, passing through `Certificate.admit`
(`checkOwned`, `capturedWork ≤ Anf.maxCapturedWork`, `paramTotal ≤ Anf.maxParamTotal`),
RC lowering, backend allocation/layout, and `Cert.readBack`. -/
def finishPlainRcWith (cfg : Config) (front : ProducedFir) (own : Own.Plain.Program)
    (encoded? : Option Lean.Json := none) : Except Err Produced :=
  finishPlainRcWithM Stages.pure "own" cfg front own encoded?

section
variable {m : Type → Type} [Monad m] [MonadExceptOf Err m]

/-- `finishPlainRcCert` over a stage runner. -/
def finishPlainRcCertM (S : Stages m) (cfg : Config) (front : ProducedFir) : m Produced := do
  S.run "own: checkParamTotal" fun _ =>
    (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
  S.run "own: domain" fun _ =>
    if Own.Plain.programDomain front.fir && Own.Plain.checkBoolPins front.fir then .ok ()
    else .error { stage := .cert, code := "own.plain",
                  message := "own.cert.check: ownership proposal or source domain refused" }
  let enriched ← S.run "own: enrich" fun _ => .ok (Own.Plain.enrichFirContracts front.src front.fir)
  let fbipAttempt : m Produced := do
    let (fbipBodies, fbipBorrows, fbipUniqs) ← S.run "fbip: place" fun _ =>
      .ok (Own.Plain.Live.liveMapFull front.fir)
    let fbipOwn : Own.Plain.Program :=
      { source := enriched, bodies := fbipBodies, borrows := fbipBorrows, uniqs := fbipUniqs }
    S.run "fbip: budget" fun _ =>
      (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork fbipOwn.bodies).mapError fun message =>
        { stage := .cert, code := "own.plain", message }
    let ownJson ← S.run "fbip: encode" fun _ =>
      .ok (Own.Plain.Certificate.encodeFull front.fir fbipOwn.bodies fbipOwn.borrows fbipOwn.uniqs)
    finishPlainRcWithM S "fbip" cfg front fbipOwn (some ownJson)
  tryCatchThe Err fbipAttempt fun _ => do
    let borrowAttempt : m Produced := do
      let (borrowBodies, borrows) ← S.run "borrow: place" fun _ => .ok (Own.Plain.Live.liveMapWith front.fir)
      let borrowOwn : Own.Plain.Program := { source := enriched, bodies := borrowBodies, borrows }
      S.run "borrow: budget" fun _ =>
        (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork borrowOwn.bodies).mapError fun message =>
          { stage := .cert, code := "own.plain", message }
      let ownJson ← S.run "borrow: encode" fun _ =>
        .ok (Own.Plain.Certificate.encodeWith borrowOwn.bodies borrowOwn.borrows)
      finishPlainRcWithM S "borrow" cfg front borrowOwn (some ownJson)
    tryCatchThe Err borrowAttempt fun _ => do
      let liveAttempt : m Produced := do
        let liveBodies ← S.run "live: place" fun _ => .ok (Own.Plain.Live.liveMap front.fir)
        let liveOwn : Own.Plain.Program := { source := enriched, bodies := liveBodies }
        S.run "live: budget" fun _ =>
          (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork liveOwn.bodies).mapError fun message =>
            { stage := .cert, code := "own.plain", message }
        let ownJson ← S.run "live: encode" fun _ => .ok (Own.Plain.Certificate.encode liveOwn.bodies)
        finishPlainRcWithM S "live" cfg front liveOwn (some ownJson)
      tryCatchThe Err liveAttempt fun _ => do
        let canonicalOwn : Own.Plain.Program :=
          { source := enriched
            bodies := enriched.funs.map fun fd => Own.Plain.lowerCode (fd.params.map (·.1)) [] fd.body }
        finishPlainRcWithM S "canonical" cfg front canonicalOwn none

end

/-- Finish a plain-RC (`ixcc/rc-cert/2`) certificate directly from an already-produced
`ProducedFir`. Tries four untrusted placements of the ownership actions in turn, FBIP
(`Own.Plain.Live.liveMapFull`), borrowed liveness (`liveMapWith`), liveness (`liveMap`) and the
canonical placement, taking the first that passes everything: the captured-work budget
(`capturedWork ≤ Anf.maxCapturedWork`) and the certificate text's limits (`ownJsonFitsLimits`,
on the text `Cert.toText` writes) before the back end runs, then admission
(`Own.Plain.checkOwned`), the RC lowering, the back end and the full `Cert.readBack`. -/
def finishPlainRcCert (cfg : Config) (front : ProducedFir) : Except Err Produced :=
  finishPlainRcCertM Stages.pure cfg front

/-- `produceWith` over a stage runner. -/
def produceWithM {m : Type → Type} [Monad m] [MonadExceptOf Err m] (S : Stages m) (cfg : Config)
    (input : Recheck.Input) : m Produced := do
  let cfg := cfg.forInput input
  let front ← produceFirM S cfg input
  finishPlainRcCertM S cfg front

/-- Single-pass RC certificate producer with allocation outcomes and contract-aware
`Own.Plain.Program`. -/
def produceWith (cfg : Config) (input : Recheck.Input) : Except Err Produced :=
  produceWithM Stages.pure cfg input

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

/-! ## Array-Aware Ownership Placement & Certified RC Array Producers

Extends the plain-RC producer with an untrusted array-aware backwards-liveness placer
(`ArrLive.placeArrMap`) respecting `Own.Plain.arrSig` (checked by `Own.Plain.Certificate.admit`
and `Cfg.Rc.checkScopedProgram`), plus:
* `produceArrFir` — direct FIR-level producer + rechecker for array-using or array-free FIR
  programs (`runArrFir`);
* `finishPlainRcUnifiedCert` / `produceUnified` — unified source-level producer preserving
  100% byte-identity for all array-free programs. -/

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

end ArrLive

/-- Produce and independently recheck a certified RC certificate and ELF artifact directly from
a `Fir.Program` (handling both array-using and array-free FIR programs via
`Cfg.Rc.Public.lowerUnified`). -/
def produceArrFir (cfg : Config) (fir : Fir.Program)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err (ArrFirCert × ArrFirArtifact) := do
  let ownJson :=
    if fir.hasArrPrim then
      Own.Plain.Certificate.encode (ArrLive.placeArrMap fir)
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
  let fir := Own.Plain.Sink.run rawFir
  let (cert, artifact) ← produceArrFir cfg fir ll
  return (fir, cert, artifact)

/-- Unified front-end producer using `Fir.lowerArr` (identical to `produceFir` on all array-free
programs via `Fir.Proof.lowerArr_eq_lower_of_arrFree`). -/
def produceFirUnified (cfg : Config) (inp : Recheck.Input) : Except Err ProducedFir := do
  let P := inp.program
  let (table, tableDiags, tableStats) := Src.Table.build cfg.table P inp.hints.proposals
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
  let (anf, stages) ← Recheck.produceClosures src trace
  let rawFir ← (Fir.lowerArr anf).mapError Err.ofFir
  let fir := Own.Plain.Sink.run rawFir
  pure { src, checked, lam, anf, fir, rawFir
         tableCert := Src.Table.TableCert.ofTable table
         relevance := ann
         mid := trace.cert
         tableDiags, tableStats, fires := trace.fires, stages
         wordHints := Src.Table.wordHints src adm.reached }

/-- Unified plain-RC certificate finisher: dispatches array-free programs identically to
`finishPlainRcCert` (100% byte-identical), and uses `ArrLive.placeArrMap` +
`Cfg.Rc.Public.lowerUnified` on array-using programs. -/
def finishPlainRcUnifiedCert (cfg : Config) (front : ProducedFir)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Produced := do
  if !front.fir.hasArrPrim then
    finishPlainRcCert cfg front
  else
    (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    unless Own.Plain.programDomain front.fir && Own.Plain.checkBoolPins front.fir do
      throw { stage := .cert, code := "own.plain",
              message := "own.cert.check: ownership proposal or source domain refused" }
    let enriched := Own.Plain.enrichFirContracts front.src front.fir
    let bodies := ArrLive.placeArrMap front.fir
    let arrOwn : Own.Plain.Program := { source := enriched, bodies }
    (Own.Plain.Certificate.checkBudget Anf.maxCapturedWork bodies).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    let ownJson := Own.Plain.Certificate.encode bodies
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
    let (xv, _) ← (Xv.Select.run lowered.runtime.program).mapError Err.ofSelect
    let allocated ← (Xv.Alloc.runProducer cfg.env xv).mapError fun message =>
      { stage := .alloc, code := "alloc.fallback", message }
    let frames := Xv.Stacking.produce allocated.program
    let stacked ← (Xv.Stacking.run allocated.program frames reps cfg.env).mapError
      (Err.ofBackend ∘ .stacking)
    let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
    let base : Recheck.Cert :=
      { table := front.tableCert, relevance := front.relevance, mid := front.mid
        alloc := allocated.outs, frames, order }
    let ⟨text, cert, read⟩ ← Cert.readBack { base, own := ownJson }
    pure { cert, text, read, front, own := arrOwn, alloc := allocated.outcomes }

/-- Unified source-level RC producer and rechecker (`runUnified`).
Identical to `produce` on all array-free programs. -/
def produceUnified (cfg : Config) (input : Recheck.Input)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err (Cert × Artifact) := do
  let cfg := cfg.forInput input
  let front ← produceFirUnified cfg input
  let p ← finishPlainRcUnifiedCert cfg front ll
  let artifact ← runUnified cfg input.program p.cert ll
  return (p.cert, artifact)

end IxCC.Recheck.RcReplay
