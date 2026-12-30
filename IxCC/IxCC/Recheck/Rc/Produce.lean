import IxCC.Recheck.Rc.Replay
import IxCC.Recheck.Produce
import IxCC.Anf.DictSpec
import IxCC.Own.Plain.Live
import IxCC.Own.ModeLower
import IxCC.Own.Plain.ModeElide
import IxCC.Own.SplitUnique
import IxCC.Recheck.Codec.RcCertFile

set_option autoImplicit false

namespace IxCC.Own.Plain

open IxCC.Ixon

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
  | .spec g _ | .worker g _ => progKeyResultBy src look g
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

/-- Whether a verified array layout holds a raw 64-bit register or a raw 64-bit result. -/
def arrLayoutHasWord64 (L : Cfg.Rc.Raw.ArrLayout) : Bool :=
  L.rets.toList.any (fun e => e.2 == .w64) ||
    L.vars.toList.any fun e => e.2.toList.any fun r => r.2 == .w64

/-- Whether the plain-RC route holds raw 64-bit registers for `P`: `P` has a primitive on 64-bit
words (`programHasWord64`, checked first) and the verified layout the plain-RC lowering uses
(`Cfg.Rc.ArrayNative.verifiedArrLayout`) holds a raw 64-bit register or result. A choice of policy
only, trusted for nothing: the lowering recomputes and checks the layout. -/
def rawWords (P : Fir.Program) : Bool :=
  programHasWord64 P && arrLayoutHasWord64 (Cfg.Rc.ArrayNative.verifiedArrLayout P)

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
  /-- Pre-normalization optimized FIR (`FirOpt.runRaw cfg.copyGate rawFir`), preserving written
  `contracts`/`result`/`letContracts` on the exact `fir` function IDs. -/
  firRawOpt : Fir.Program := fir
  /-- Whether any source constant carries `@[no_rc]`, which makes the producer propose
  deep-uniqueness ownership. -/
  hasNoRc : Bool := false
  /-- Whether the table was built for a route that lowers `Array` natively
  (`Table.Config.nativeArrays`). -/
  nativeArrays : Bool := false
  tableCert : Src.Table.TableCert
  relevance : Src.Relevance.Ann
  mid : Anf.Pipeline.Cert
  tableDiags : Array Src.Diag
  tableStats : Src.Table.Stats
  fires : Anf.Walk.Fires
  stages : List (String × Anf.Program)
  /-- The word hints after admission (`Src.Table.wordHints`, stage W1). -/
  wordHints : Array Src.Diag := #[]

/-- Contract-enriched optimized FIR for `front` (merging both `Fir.lowerArr` contracts
preserved through `FirOpt.runRaw` and source-level contracts from `front.src`). -/
def ProducedFir.enrichedFir (front : ProducedFir) : Fir.Program :=
  Own.Plain.enrichFirContracts front.src front.firRawOpt

/-- Adaptive ANF + closures producer: runs the standard `Anf.Pipeline.produce`
schedule on normal programs (falling back to `Anf.DictSpec.produce` if standard
declines or leaves residual closures), and tries `Anf.DictSpec.produce` first on
large multi-constructor `.recStar` programs (`Anf.DictSpec.shouldPreferDictSpec`)
to avoid minutes of doomed default rounds before `defun.budget`. Every accepted
trace carries a standard `Anf.Pipeline.Cert` verified by unmodified `Recheck.anfOf`. -/
def produceAnfAdaptive (src : Src.Program) (budgets : Anf.Pipeline.Budgets)
    (lam : Lam.Program) (cap : Nat := Anf.maxBackWork)
    (splitUserRoots? : Option Nat := none) :
    Except Err (Anf.Pipeline.Trace × Anf.Program × List (String × Anf.Program)) :=
  let finishTrace (trace0 : Anf.Pipeline.Trace) :
      Except Err (Anf.Pipeline.Trace × Anf.Program × List (String × Anf.Program)) := do
    let trace := match splitUserRoots? with
      | some nUser =>
        Anf.DictSpec.separateRootGroupsPost budgets
          (Anf.DictSpec.separateRootGroups budgets trace0 nUser cap) nUser cap
      | none => trace0
    let (anf, stages) ← Recheck.produceClosures src trace cap
    pure (trace, anf, stages)
  let runStd : Unit → Except Err (Anf.Pipeline.Trace × Anf.Program × List (String × Anf.Program)) :=
    fun _ => do
      let trace ← (Anf.Pipeline.produce budgets lam).mapError fun m =>
        { stage := .anf, code := "anf.produce", message := m }
      finishTrace trace
  let dictTrace (c : Nat) : Except Err Anf.Pipeline.Trace :=
    (Anf.DictSpec.produce budgets lam c (splitUserRoots? := splitUserRoots?) (postCap := cap)).mapError fun m =>
      { stage := .anf, code := "anf.produce", message := m }
  let dictCap := if splitUserRoots?.isSome && cap > Anf.maxBackWork then cap - cap / 16 else cap
  let runDict : Unit → Except Err (Anf.Pipeline.Trace × Anf.Program × List (String × Anf.Program)) :=
    fun _ => do
      let trace ← (dictTrace dictCap).mapError fun e =>
        { e with message := s!"dictTrace({dictCap}): {e.message}" }
      match finishTrace trace with
      | .ok r => pure r
      | .error e =>
        let lastInfo := match trace.stages.getLast? with
          | some (nm, q) => s!" [last={nm} funs={q.size} bw={Anf.backWork q} fo={Anf.firstOrder q}]"
          | none => ""
        let e' := { e with message := s!"finishTrace({cap}): {e.message}{lastInfo}" }
        -- A `defun.*` failure (e.g. `defun.budget`: too many closure keys) cannot be fixed by
        -- starving `DictSpec` of budget; only a post-P8 `backWork` overflow benefits from
        -- reserving headroom.
        if e.code.startsWith "defun." then throw e'
        else
          match dictTrace (cap - cap / 4) >>= finishTrace with
          | .ok r => pure r
          | .error _ => throw e'
  let preferDict := Anf.DictSpec.shouldPreferDictSpec lam ||
    (splitUserRoots?.isSome && lam.globals.size ≥ 256)
  if preferDict then
    match runDict () with
    | .ok r => .ok r
    | .error eDict =>
      if Anf.DictSpec.shouldPreferDictSpec lam && cap > Anf.maxBackWork then
        .error { eDict with message := s!"dictSpec: {eDict.code}: {eDict.message}" }
      else
        match runStd () with
        | .ok r => .ok r
        | .error eStd =>
          .error { eDict with message := s!"dictSpec: {eDict.code}: {eDict.message} (std fallback: {eStd.message})" }
  else
    match runStd () with
    | .ok r@(trStd, anfStd, _) =>
      let stdPre := ((trStd.stages.getLast?).map Prod.snd).getD anfStd
      let stdShared := match splitUserRoots? with
        | some nUser => Anf.DictSpec.hasSharedRootGlobals anfStd nUser
        | none => false
      if Anf.firstOrder stdPre && !stdShared then .ok r
      else
        match runDict () with
        | .ok rDict@(trDict, anfDict, _) =>
          let dictPre := ((trDict.stages.getLast?).map Prod.snd).getD anfDict
          let dictShared := match splitUserRoots? with
            | some nUser => Anf.DictSpec.hasSharedRootGlobals anfDict nUser
            | none => false
          if (stdShared && !dictShared) ||
              (!dictShared && (Anf.firstOrder dictPre || anfDict.size < anfStd.size)) then
            .ok rDict
          else .ok r
        | .error _ => .ok r
    | .error e =>
      match runDict () with
      | .ok r => .ok r
      | .error _ => .error e

private def parMapTable {α β : Type} (xs : Array α) (f : α → β) : Array β :=
  if xs.size < 4 then xs.map f
  else
    let tasks := xs.map fun x => Task.spawn fun _ => f x
    tasks.map Task.get

/-- Producer-side equivalent of `Src.Table.build` using a parallel-built `RefsCache` (sharing
computed `declRefs` and already-verified axiom-clean sets across all `word`, `limb`, `csimp`, and
`eqn` proposals). Untrusted: every produced table is validated by `validateTableProducer` and
replayed from `TableCert` via `Src.Table.ofCert`. -/
private def buildTableProducerWithCache (cfg : Src.Table.Config) (p : Src.Program)
    (hints : Array Src.Proposal) :
    Src.Table × Array Src.Diag × Src.Table.Stats × Src.Table.RefsCache := Id.run do
  let n := p.size
  let index := Src.Table.addrIndex p
  let lookup := fun (a : Ixon.Address) => index.get? a
  let mut resolve : Src.NatMap Src.Resolve := .leaf
  let mut diags : Array Src.Diag := #[]
  let mut stats : Src.Table.Stats := {}
  let mut refsCache : Src.Table.RefsCache := Src.Table.RefsCache.parBuild p
  let hintDiag := fun (prop : Src.Proposal) (msg : String) =>
    ({ code := "hint", addr := some prop.subject, name := prop.name?, message := msg } : Src.Diag)
  for c in [0:n] do
    if let some op := Src.Pinned.primAt? p.known.pins (p.addr c) then
      match Src.Table.checkPrim p c op cfg.prims with
      | .ok () =>
        resolve := resolve.insert c (.prim op)
        stats := { stats with primAccepted := stats.primAccepted.push c }
      | .error msg =>
        if cfg.prims.contains op then
          diags := diags.push { code := "hint", addr := some (p.addr c), message := msg }
  if cfg.words then
    for prop in hints do
      if prop.kind != .word then continue
      let (res, cache') := Src.Table.wordProposalC cfg p index refsCache prop
      refsCache := cache'
      match res with
      | .ok (f, entry) =>
        if (resolve.get? f).isNone then
          resolve := resolve.insert f entry
          stats := { stats with wordAccepted := stats.wordAccepted.push f }
      | .error msg => diags := diags.push (hintDiag prop msg)
  if cfg.autoArrays || cfg.arrayHints then
    let arrRes := parMapTable (hints.filter (·.kind == .array)) fun prop =>
      (prop, Src.Table.arrayProposal p index prop)
    for (prop, res) in arrRes do
      match res with
      | .ok (f, entry) =>
        if (resolve.get? f).isNone then
          resolve := resolve.insert f entry
          stats := { stats with arrayAccepted := stats.arrayAccepted.push f }
      | .error msg => diags := diags.push (hintDiag prop msg)
  if cfg.autoArrays then
    let apins := Src.Table.ArrayPins.forProgram p
    for c in [0:n] do
      if (resolve.get? c).isSome then continue
      let addrN := Src.Pinned.addrNat (p.addr c)
      if let some (op, _) := apins.arrayOps.find? (·.2 == addrN) then
        if op == .mk then continue
        match Src.Table.checkArrayPrim apins p c op with
        | .ok () =>
          resolve := resolve.insert c (.array op c)
          stats := { stats with arrayAccepted := stats.arrayAccepted.push c }
        | .error _ => pure ()
    if cfg.nativeArrays || !stats.arrayAccepted.isEmpty then
      if let some cMk := p.known.arrayMk then
        if (resolve.get? cMk).isNone then
          match Src.Table.checkArrayPrim apins p cMk .mk with
          | .ok () =>
            resolve := resolve.insert cMk (.array .mk cMk)
            stats := { stats with arrayAccepted := stats.arrayAccepted.push cMk }
          | .error _ => pure ()
  if cfg.words then
    for prop in hints do
      if prop.kind != .limb then continue
      let (res, cache') := Src.Table.limbProposalC cfg p index refsCache prop
      refsCache := cache'
      match res with
      | .ok (f, entry) =>
        if (resolve.get? f).isNone then
          resolve := resolve.insert f entry
          stats := { stats with limbAccepted := stats.limbAccepted.push f }
      | .error msg => diags := diags.push (hintDiag prop msg)
  for prop in hints do
    if prop.kind != .csimp then continue
    let (res, cache') := Src.Table.csimpProposalC p index refsCache prop
    refsCache := cache'
    match res with
    | .ok (f, entry) =>
      if (resolve.get? f).isNone then
        resolve := resolve.insert f entry
        stats := { stats with csimpAccepted := stats.csimpAccepted.push f }
    | .error msg => diags := diags.push (hintDiag prop msg)
  for f in [0:n] do
    if let some (.csimp g _ _) := resolve.get? f then
      let targetOk := (Src.Table.safeDefn? p g).isSome || (resolve.get? g).isSome
      unless targetOk && Src.Table.csimpAcyclic resolve n f do
        resolve := resolve.erase f
        let d : Src.Diag := { code := "hint", addr := some (p.addr f)
                              message := "csimp: target not admissible or redirect cycle" }
        diags := diags.push d
  for prop in hints do
    if prop.kind != .eqn then continue
    let (res, cache') := Src.Table.eqnProposalC p index refsCache prop
    refsCache := cache'
    match res with
    | .ok (f, entry) =>
      stats := { stats with eqnAccepted := stats.eqnAccepted.push f }
      if (resolve.get? f).isNone then resolve := resolve.insert f entry
    | .error msg =>
      if let some f := lookup prop.subject then
        stats := { stats with eqnRefused := stats.eqnRefused.push (f, msg) }
      diags := diags.push (hintDiag prop msg)
  for f in [0:n] do
    if let some (.eqn ..) := resolve.get? f then
      unless Src.Table.eqnAcyclic p resolve f do
        resolve := resolve.erase f
        let d : Src.Diag := { code := "hint", addr := some (p.addr f)
                              message := "eqn: cyclic unconditional unfolding" }
        diags := diags.push d
  let explicitCases := hints.filterMap fun prop =>
    if prop.kind == .case then lookup prop.subject else none
  let candidates := Src.Table.caseCandidates p
  for c in candidates ++ explicitCases do
    if (resolve.get? c).isSome then continue
    match Src.Table.checkCase p c with
    | .ok entry =>
      resolve := resolve.insert c entry
      stats := { stats with caseAccepted := stats.caseAccepted.push c }
    | .error msg =>
      if explicitCases.contains c then
        diags := diags.push { code := "hint", addr := some (p.addr c), message := msg }
  let mut lazy : Src.NatMap Nat := .leaf
  let pinnedLazy := Src.Pinned.allLazyRows.filterMap fun (name, hex, arity) =>
    (lookup (Src.Pinned.addr hex)).map (·, arity, name)
  let hintedLazy := hints.toList.filterMap fun prop =>
    if prop.kind == .lazy then
      match lookup prop.subject, prop.arity? with
      | some c, some a => some (c, a, prop.name?.getD "")
      | _, _ => none
    else none
  for (c, arity, name) in pinnedLazy ++ hintedLazy do
    if (lazy.get? c).isSome then continue
    let paired := !Src.Table.pinnedLazy p c arity && (resolve.get? c).isSome
    match Src.Table.checkLazy p c arity, paired with
    | .ok (), false =>
      lazy := lazy.insert c arity
      stats := { stats with lazyAccepted := stats.lazyAccepted.push c }
    | .ok (), true =>
      let d : Src.Diag := { code := "hint", addr := some (p.addr c), name := some name
                            message := "lazy: a sparse casesOn's row beside a resolve entry" }
      diags := diags.push d
    | .error msg, _ =>
      let d : Src.Diag := { code := "hint", addr := some (p.addr c), name := some name
                            message := msg }
      diags := diags.push d
  for c in candidates do
    if (lazy.get? c).isSome || (resolve.get? c).isSome then continue
    if let .ok arity := Src.Table.checkSparseCases p c then
      if let .ok () := Src.Table.checkLazy p c arity then
        lazy := lazy.insert c arity
        stats := { stats with sparseAccepted := stats.sparseAccepted.push c }
  let mut opaqueByValue : Src.NatSet := .leaf
  for n in p.known.pins.opaqueByValue ++ Src.Pinned.dr4OpaqueByValuePins do
    if let some c := lookup (Src.Pinned.addrOfNat n) then
      if let some (.defn _ .safe _ _ _) := p.decl? c then
        if !opaqueByValue.contains c then
          opaqueByValue := opaqueByValue.insert c
          stats := { stats with opaqueByValue := stats.opaqueByValue.push c }
  let mut inline : Src.NatSet := .leaf
  for prop in hints do
    if prop.kind != .inline then continue
    match lookup prop.subject with
    | some c =>
      match Src.Table.checkInline p c cfg.inlineCap with
      | .ok () => inline := inline.insert c
      | .error msg => diags := diags.push (hintDiag prop msg)
    | none => diags := diags.push (hintDiag prop s!"inline: subject {Src.Table.notRead}")
  let recKind := Src.NatMap.ofOptions ((List.range n).map (Src.Table.deriveRecKind p))
  let mut guess : Src.NatMap Src.GuessEntry := .leaf
  for prop in hints do
    if prop.kind != .guess then continue
    match Src.Table.guessProposal p index prop with
    | .ok (f, entry) =>
      if (guess.get? f).isNone then
        guess := guess.insert f entry
        stats := { stats with guessAccepted := stats.guessAccepted.push f }
    | .error msg =>
      if let some f := lookup prop.subject then
        stats := { stats with guessRefused := stats.guessRefused.push (f, msg) }
      diags := diags.push (hintDiag prop msg)
  return ({ resolve, recKind, lazy, inline, opaqueByValue, guess }, diags, stats, refsCache)

private def buildTableProducer (cfg : Src.Table.Config) (p : Src.Program)
    (hints : Array Src.Proposal) : Src.Table × Array Src.Diag × Src.Table.Stats :=
  let (t, d, s, _) := buildTableProducerWithCache cfg p hints
  (t, d, s)

/-- Producer-side equivalent of `Src.Table.validate` reusing a pre-warmed `RefsCache`.
Untrusted: replay paths run `Src.Table.ofCert` / `Src.Table.validate`. -/
private def validateTableProducerWithCache (cfg : Src.Table.Config) (p : Src.Program)
    (refsCache0 : Src.Table.RefsCache) : Except String Unit := do
  unless Src.Pinned.knownOk p do throw "known: a pinned constant is misidentified"
  let mut cache := refsCache0
  for (c, r) in p.table.resolve.toList do
    let (res, cache') := Src.Table.validateResolveC cfg p cache c r
    cache := cache'
    match res with
    | .ok () => pure ()
    | .error msg => throw s!"table entry of constant {c}: {msg}"
  Src.Table.validateEach (Src.Table.validateRecKind p) p.table.recKind.toList
  Src.Table.validateEach (Src.Table.checkLazy p) p.table.lazy.toList
  Src.Table.lazyResolveOk p p.table.resolve p.table.lazy.toList
  Src.Table.pinnedLazyRequired p p.table.lazy
  Src.Table.validateEach (fun c (_ : Unit) => Src.Table.checkInline p c cfg.inlineCap) p.table.inline.toList
  Src.Table.validateEach (Src.Table.validateOpaque p) p.table.opaqueByValue.toList
  Src.Table.validateEach (Src.Table.Guess.validateGuess p) p.table.guess.toList

private def validateTableProducer (cfg : Src.Table.Config) (p : Src.Program) : Except String Unit :=
  validateTableProducerWithCache cfg p (Src.Table.RefsCache.parBuild p)

/-- Run the front-end (`Table.build`, the kernel annotator, `Recheck.annotation`,
`Src.admit`), `Lam.erase`, `produceAnfAdaptive`, and `Fir.lowerArr` once (identical
to `Fir.lower` on all array-free programs via `Fir.Proof.lowerArr_eq_lower_of_arrFree`). -/
def produceFir (cfg : Config) (inp : Recheck.Input) (nativeArrays : Bool := false)
    (splitUserRoots? : Option Nat := none) :
    Except Err ProducedFir := do
  let P := inp.program
  let (table, tableDiags, tableStats, refsCache) :=
    buildTableProducerWithCache { cfg.table with autoArrays := true, nativeArrays } P inp.hints.proposals
  let p0 := { P with table }
  (validateTableProducerWithCache cfg.table p0 refsCache).mapError fun m => { stage := .table, code := "table.entry", message := m }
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
  let (trace, anf, stages) ← produceAnfAdaptive src budgets lam cfg.maxBackWork splitUserRoots?
  let rawFir ← (Fir.lowerArr anf).mapError Err.ofFir
  let firRawOpt := Own.Plain.FirOpt.runRaw cfg.copyGate rawFir
  let fir := Own.Plain.plainLowerFir firRawOpt
  let hasNoRc := (inp.kernel.rd.assertsMap src).toList.any fun (_, a) => a.alloc == .noRc
  pure { src, checked, lam, anf, fir, rawFir, firRawOpt, hasNoRc, nativeArrays
         tableCert := Src.Table.TableCert.ofTable table
         relevance := ann
         mid := trace.cert
         tableDiags, tableStats, fires := trace.fires, stages
         wordHints := Src.Table.wordHints src adm.reached }

/-- Opt-in profiled `produceFir` for `IXCC_PHASE_LOG=1`. -/
def produceFirProfiled (cfg : Config) (inp : Recheck.Input) (nativeArrays : Bool := false)
    (splitUserRoots? : Option Nat := none)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    IO (Except Err ProducedFir) := do
  let _ := addrNames
  let log := fun (name : String) (t0 : Nat) => do
    let t1 ← IO.monoMsNow
    IO.eprintln s!"[ixcc-phase] fir.{name}: {t1 - t0} ms"
    pure t1
  let t0 ← IO.monoMsNow
  let P := inp.program
  let tcfg := { cfg.table with autoArrays := true, nativeArrays }
  let (table, tableDiags, tableStats, refsCache) :=
    buildTableProducerWithCache tcfg P inp.hints.proposals
  let t1 ← log s!"tableBuild(progSz={P.size},hints={inp.hints.proposals.size},res={table.resolve.toList.length},prim={tableStats.primAccepted.size},word={tableStats.wordAccepted.size},arr={tableStats.arrayAccepted.size},csimp={tableStats.csimpAccepted.size},eqnAcc={tableStats.eqnAccepted.size},eqnRef={tableStats.eqnRefused.size},case={tableStats.caseAccepted.size},lazy={tableStats.lazyAccepted.size},sparse={tableStats.sparseAccepted.size})" t0
  let p0 := { P with table }
  match (validateTableProducerWithCache cfg.table p0 refsCache).mapError (fun m =>
      ({ stage := .table, code := "table.entry", message := m } : Err)) with
  | .error e => return .error e
  | .ok () => pure ()
  let t2 ← log "tableValidate" t1
  let ann ← match (inp.kernel.annotateChecked p0).mapError (fun m =>
      ({ stage := .relevance, code := "relevance-oracle", message := m } : Err)) with
    | .error e => return .error e
    | .ok a => pure a
  let t3 ← log "annotate" t2
  let (src, checked) ← match Src.Recheck.annotation p0 ann with
    | .ok r => pure r
    | .error (.install m) => return .error { stage := .relevance, code := "relevance-S1", message := m }
    | .error (.relevance errs) =>
      return .error { stage := .relevance, code := s!"relevance-{(errs[0]?.map (·.rule)).getD "S1"}",
                      message := "; ".intercalate (errs.toList.take 8 |>.map (·.render p0)) }
    | .error (.table m) => return .error { stage := .table, code := "table.entry", message := m }
  let t4 ← log "recheckAnn" t3
  let adm ← match Src.admit src (Recheck.sidecarName inp.hints) cfg.admit with
    | .ok adm => pure adm
    | .error diags =>
      let d := diags[0]?.getD (Src.Diag.of "admit" "rejected")
      return .error { Err.ofDiag .admit d with message := "; ".intercalate (diags.toList.map fun d => (splitCode d.render).2) }
  let t5 ← log s!"admit(reached={adm.reached.toList.length})" t4
  let (lam, _) ← match (Lam.erase src checked).mapError Err.ofErase with
    | .error e => return .error e
    | .ok r => pure r
  let preferDict := Anf.DictSpec.shouldPreferDictSpec lam ||
    (splitUserRoots?.isSome && lam.globals.size ≥ 256)
  let t6 ← log s!"erase(globals={lam.globals.size},preferDict={preferDict})" t5
  let budgets := Recheck.withAssertedNoInline inp.kernel.rd src cfg.budgets
  let finishTraceP (tag : String) (trace0 : Anf.Pipeline.Trace) :
      IO (Except Err (Anf.Pipeline.Trace × Anf.Program × List (String × Anf.Program))) := do
    let ta ← IO.monoMsNow
    let trace1 := match splitUserRoots? with
      | some nUser => Anf.DictSpec.separateRootGroups budgets trace0 nUser cfg.maxBackWork
      | none => trace0
    let tb ← log s!"anf.{tag}.sepPre(steps={trace1.cert.steps.length},post={trace1.cert.post.isSome})" ta
    let trace := match splitUserRoots? with
      | some nUser => Anf.DictSpec.separateRootGroupsPost budgets trace1 nUser cfg.maxBackWork
      | none => trace1
    let tc ← log s!"anf.{tag}.sepPost" tb
    match Recheck.produceClosures src trace cfg.maxBackWork with
    | .error e => return .error e
    | .ok (anf, stages) =>
      let _ ← log s!"anf.{tag}.closures(anfSz={anf.size})" tc
      return .ok (trace, anf, stages)
  let runStdP : IO (Except Err (Anf.Pipeline.Trace × Anf.Program × List (String × Anf.Program))) := do
    let ta ← IO.monoMsNow
    match (Anf.Pipeline.produce budgets lam).mapError (fun m =>
        ({ stage := .anf, code := "anf.produce", message := m } : Err)) with
    | .error e =>
      let _ ← log s!"anf.std.produce.ERR({e.message})" ta
      return .error e
    | .ok trace =>
      let _ ← log s!"anf.std.produce(steps={trace.cert.steps.length},post={trace.cert.post.isSome})" ta
      finishTraceP "std" trace
  let dictCap := if splitUserRoots?.isSome && cfg.maxBackWork > Anf.maxBackWork then
    cfg.maxBackWork - cfg.maxBackWork / 16 else cfg.maxBackWork
  let runDictP : IO (Except Err (Anf.Pipeline.Trace × Anf.Program × List (String × Anf.Program))) := do
    let ta ← IO.monoMsNow
    match (Anf.DictSpec.produce budgets lam dictCap (splitUserRoots? := splitUserRoots?) (postCap := cfg.maxBackWork)).mapError (fun m =>
        ({ stage := .anf, code := "anf.produce", message := m } : Err)) with
    | .error e =>
      let _ ← log s!"anf.dict.produce.ERR({e.message})" ta
      return .error e
    | .ok trace =>
      let _ ← log s!"anf.dict.produce(steps={trace.cert.steps.length},post={trace.cert.post.isSome})" ta
      match ← finishTraceP "dict" trace with
      | .ok r => return .ok r
      | .error e =>
        if e.code.startsWith "defun." then return .error e
        else
          let tb ← IO.monoMsNow
          match (Anf.DictSpec.produce budgets lam (cfg.maxBackWork - cfg.maxBackWork / 4)
              (splitUserRoots? := splitUserRoots?) (postCap := cfg.maxBackWork)).mapError (fun m =>
              ({ stage := .anf, code := "anf.produce", message := m } : Err)) with
          | .error _ => return .error e
          | .ok trace2 =>
            let _ ← log "anf.dict.retry" tb
            match ← finishTraceP "dict2" trace2 with
            | .ok r => return .ok r
            | .error _ => return .error e
  let anfRes : Except Err (Anf.Pipeline.Trace × Anf.Program × List (String × Anf.Program)) ←
    if preferDict then
      match ← runDictP with
      | .ok r => pure (.ok r)
      | .error eDict =>
        if Anf.DictSpec.shouldPreferDictSpec lam && cfg.maxBackWork > Anf.maxBackWork then pure (.error eDict)
        else runStdP
    else
      match ← runStdP with
      | .ok r@(trStd, anfStd, _) =>
        let stdPre := ((trStd.stages.getLast?).map Prod.snd).getD anfStd
        let stdShared := match splitUserRoots? with
          | some nUser => Anf.DictSpec.hasSharedRootGlobals anfStd nUser
          | none => false
        IO.eprintln s!"[ixcc-phase] fir.anf.stdCheck(fo={Anf.firstOrder stdPre},shared={stdShared})"
        if Anf.firstOrder stdPre && !stdShared then pure (.ok r)
        else
          match ← runDictP with
          | .ok rDict@(trDict, anfDict, _) =>
            let dictPre := ((trDict.stages.getLast?).map Prod.snd).getD anfDict
            let dictShared := match splitUserRoots? with
              | some nUser => Anf.DictSpec.hasSharedRootGlobals anfDict nUser
              | none => false
            if (stdShared && !dictShared) ||
                (!dictShared && (Anf.firstOrder dictPre || anfDict.size < anfStd.size)) then
              pure (.ok rDict)
            else pure (.ok r)
          | .error _ => pure (.ok r)
      | .error e =>
        match ← runDictP with
        | .ok r => pure (.ok r)
        | .error _ => pure (.error e)
  let (trace, anf, stages) ← match anfRes with
    | .error e => return .error e
    | .ok r => pure r
  let t7 ← log "anf" t6
  let rawFir ← match (Fir.lowerArr anf).mapError Err.ofFir with
    | .error e => return .error e
    | .ok r => pure r
  let t8 ← log s!"firLower(funs={rawFir.funs.size})" t7
  let firRawOpt := Own.Plain.FirOpt.runRaw cfg.copyGate rawFir
  let fir := Own.Plain.plainLowerFir firRawOpt
  let _ ← log s!"firOpt(funs={fir.funs.size})" t8
  let hasNoRc := (inp.kernel.rd.assertsMap src).toList.any fun (_, a) => a.alloc == .noRc
  return .ok { src, checked, lam, anf, fir, rawFir, firRawOpt, hasNoRc, nativeArrays,
               tableCert := Src.Table.TableCert.ofTable table,
               relevance := ann,
               mid := trace.cert,
               tableDiags, tableStats, fires := trace.fires, stages,
               wordHints := Src.Table.wordHints src adm.reached }

/-- What single-pass `RcReplay.produceWith` found beside the certificate. -/
structure Produced where
  cert : Cert
  /-- The certificate's file, which `cert` was read back from (`Cert.readBack`). -/
  bytes : ByteArray
  read : Cert.ofBytes bytes = .ok cert
  front : ProducedFir
  own : Own.Plain.Program
  alloc : List Xv.Alloc.Outcome

/-- Refuses an ownership proposal the certificate codec cannot carry (`Proposal.fits`: numbers below
`natBound`, nesting within `maxDepth`), before the backend runs on it. -/
def checkProposalFits (p : Own.Plain.Certificate.Proposal) : Except Err Unit :=
  if p.fits then .ok ()
  else .error { stage := .cert, code := "cert.parse",
                message := "ownership proposal exceeds the certificate codec's number or nesting bounds" }

/-- Finish a plain-RC (`ixcc/rc-cert/2`) certificate from an already-produced
`ProducedFir` and a proposed `Own.Plain.Program`, passing through `Certificate.admit`
(`checkOwnedAuto`, `capturedWork ≤ capturedBudget`, `paramTotal ≤ Anf.maxParamTotal`),
written-contract verification (`writtenHonouredE`, DO-25), RC lowering, backend
allocation/layout, and `Cert.readBack`. -/
def finishPlainRcWith (cfg : Config) (front : ProducedFir) (own : Own.Plain.Program)
    (proposal? : Option Own.Plain.Certificate.Proposal := none) : Except Err Produced := do
  let ownP := proposal?.getD (Own.Plain.Certificate.proposalWith own.bodies own.borrows)
  let admittedOwn ← (Own.Plain.Certificate.admit front.fir ownP).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  (Own.Plain.writtenHonouredE front.enrichedFir admittedOwn.borrows admittedOwn.uniqs).mapError
    fun message => { stage := .cert, code := "assert.contract.written", message }
  let some candidate := Cfg.Rc.generate front.fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  unless Cfg.Rc.checkScopedProgramAuto front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs candidate.base).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the Phase 1 RC path requires DR3/DR4 Rt.lowerRep" }
  let lowered ← (Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names } front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs).mapError
    fun message => { stage := .rt, code := "rc.lower", message }
  let reps : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
    (⟨lowered.runtime, lowered.drop⟩ : Cfg.Rc.Public.Lowered).reps
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := layout.arrEnv cfg.env
  let (xv, _) ← (Xv.Select.runFor cfg.isa lowered.runtime.program).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid
      alloc := allocated.outs, frames, order, allowRbp := cfg.env.allowRbp }
  -- the certificate as the verifier reads it: its file, read back through `Cert.ofBytes`
  -- (the ownership code was admitted above as a value; the read-back applies the codec limits)
  let ⟨bytes, cert, read⟩ ← Cert.readBack { base, own := ownP }
  pure { cert, bytes, read, front, own, alloc := allocated.outcomes }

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
`placeArrMap`). Returns `(bodies, borrows, uniqs, proposal)`. -/
def proposeArrOwn (F : Fir.Program) :
    Src.NatMap Code × BorrowSigs × UniqSigs × Own.Plain.Certificate.Proposal :=
  let (bodies, borrows, uniqs) := Own.Plain.Live.liveMapArr F
  let j := Own.Plain.Certificate.proposalFull F bodies borrows uniqs
  if (Own.Plain.Certificate.admit F j).isOk then (bodies, borrows, uniqs, j)
  else
    let (bBodies, bBorrows) := Own.Plain.Live.liveMapWithArr F
    let jb := Own.Plain.Certificate.proposalWith bBodies bBorrows
    if (Own.Plain.Certificate.admit F jb).isOk then (bBodies, bBorrows, .leaf, jb)
    else
      let pBodies := placeArrMap F
      (pBodies, .leaf, .leaf, Own.Plain.Certificate.proposal pBodies)

end ArrLive

private def finishPlainRcArrayWith (cfg : Config) (front : ProducedFir)
    (own : Own.Plain.Program) (ownP : Own.Plain.Certificate.Proposal)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Produced := do
  (Own.Plain.Certificate.checkBudget (Own.Plain.Certificate.capturedBudget front.fir) own.bodies).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  checkProposalFits ownP
  let admittedOwn ← (Own.Plain.Certificate.admit front.fir ownP).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  (Own.Plain.writtenHonouredE front.enrichedFir admittedOwn.borrows admittedOwn.uniqs).mapError
    fun message => { stage := .cert, code := "assert.contract.written", message }
  let some candidate := Cfg.Rc.generate front.fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  unless Cfg.Rc.checkScopedProgram front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  let lowered ← (Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names } front.fir admittedOwn.bodies
      candidate admittedOwn.borrows admittedOwn.uniqs ll).mapError
    fun message => { stage := .rt, code := "rc.lower", message }
  let reps : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
    (⟨lowered.runtime, lowered.drop⟩ : Cfg.Rc.Public.Lowered).reps
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := layout.arrEnv cfg.env
  let (xv, _) ← (Xv.Select.runFor cfg.isa lowered.runtime.program).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid
      alloc := allocated.outs, frames, order, allowRbp := cfg.env.allowRbp }
  let ⟨bytes, cert, read⟩ ← Cert.readBack { base, own := ownP }
  pure { cert, bytes, read, front, own, alloc := allocated.outcomes }

/-- Shared plain-RC ownership-proposal selection cascade (array-aware or array-free),
invoking `finish own proposal` on each candidate in priority order after enforcing
`checkBudget` and `checkProposalFits`. Shared by `finishPlainRcCert` (`--rc on`) and
`OptReplay.finishPlainRcOptCert` (`--rc on --opt`). -/
def withPlainRcProposal {α : Type} (front : ProducedFir)
    (finish : Own.Plain.Program → Own.Plain.Certificate.Proposal → Except Err α) : Except Err α := do
  let enriched := front.enrichedFir
  let hasWritten := !Own.Plain.writtenHonoured enriched .leaf .leaf
  let failCode := if hasWritten then "assert.contract.written" else "own.plain"
  (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
    { stage := .cert, code := failCode, message }
  unless Own.Plain.contractProgramDomain front.fir && Own.Plain.checkBoolPins front.fir do
    throw { stage := .cert, code := failCode,
            message := "own.cert.check: ownership proposal or source domain refused" }
  let tryProp (own : Own.Plain.Program) (ownP : Own.Plain.Certificate.Proposal) : Except Err α := do
    (Own.Plain.Certificate.checkBudget (Own.Plain.Certificate.capturedBudget front.fir) own.bodies).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    checkProposalFits ownP
    finish own ownP
  if front.fir.hasArrPrim then
    let (arrBodies, arrBorrows, arrUniqs) := Own.Plain.Live.liveMapArr enriched
    let fullOwn : Own.Plain.Program :=
      { source := enriched, bodies := arrBodies, borrows := arrBorrows, uniqs := arrUniqs }
    let fullP := Own.Plain.Certificate.proposalFull front.fir arrBodies arrBorrows arrUniqs
    match tryProp fullOwn fullP with
    | .ok r => pure r
    | .error _ =>
      let (bBodies, bBorrows) := Own.Plain.Live.liveMapWithArr enriched
      let borrowOwn : Own.Plain.Program := { source := enriched, bodies := bBodies, borrows := bBorrows }
      let borrowP := Own.Plain.Certificate.proposalWith bBodies bBorrows
      match tryProp borrowOwn borrowP with
      | .ok r => pure r
      | .error _ =>
        (Own.Plain.writtenHonouredE enriched .leaf .leaf).mapError fun message =>
          { stage := .cert, code := "assert.contract.written", message }
        let bodies := ArrLive.placeArrMap front.fir
        let arrOwn : Own.Plain.Program := { source := enriched, bodies }
        tryProp arrOwn (Own.Plain.Certificate.proposal bodies)
  else
    let (fbipBodies, fbipBorrows, fbipUniqs) := Own.Plain.Live.liveMapFull enriched
    let needDeep := front.hasNoRc || !Own.Plain.writtenHonoured enriched fbipBorrows fbipUniqs
    let deepAttempt : Except Err α := do
      unless needDeep do
        throw { stage := .cert, code := "own.plain",
                message := "deep-unique ownership is proposed only for @[no_rc] code and unhonoured written contracts" }
      let (deepBodies, deepBorrows, deepUniqs, _, _, _) := Own.Plain.Live.liveMapDeep enriched
      let deepOwn : Own.Plain.Program :=
        { source := enriched, bodies := deepBodies, borrows := deepBorrows, uniqs := deepUniqs }
      tryProp deepOwn (Own.Plain.Certificate.proposalFull front.fir deepBodies deepBorrows deepUniqs)
    match deepAttempt with
    | .ok r => pure r
    | .error _ =>
    let fbipOwn : Own.Plain.Program :=
      { source := enriched, bodies := fbipBodies, borrows := fbipBorrows, uniqs := fbipUniqs }
    match tryProp fbipOwn (Own.Plain.Certificate.proposalFull front.fir fbipBodies fbipBorrows fbipUniqs) with
    | .ok r => pure r
    | .error _ =>
      let (borrowBodies, borrows) := Own.Plain.Live.liveMapWith enriched
      let borrowOwn : Own.Plain.Program := { source := enriched, bodies := borrowBodies, borrows }
      match tryProp borrowOwn (Own.Plain.Certificate.proposalWith borrowBodies borrows) with
      | .ok r => pure r
      | .error _ =>
        let liveBodies := Own.Plain.Live.liveMap enriched
        let liveOwn : Own.Plain.Program := { source := enriched, bodies := liveBodies }
        match tryProp liveOwn (Own.Plain.Certificate.proposal liveBodies) with
        | .ok r => pure r
        | .error _ =>
          (Own.Plain.writtenHonouredE enriched .leaf .leaf).mapError fun message =>
            { stage := .cert, code := "assert.contract.written", message }
          let canonicalBodies := enriched.funs.map fun fd => Own.Plain.lowerCode (fd.params.map (·.1)) [] fd.body
          let canonicalOwn : Own.Plain.Program := { source := enriched, bodies := canonicalBodies }
          tryProp canonicalOwn (Own.Plain.Certificate.proposal canonicalBodies)

/-- Fail-closed guard for zero-RC / immortal certificate emission (`ixcc/cert/1`,
`ixcc/opt-cert/1`): refuses with `code := "assert.contract.written"` whenever `front`
carries any enforced written `@borrowed`/`@unique` contract, matching the verifier's
`DefAsserts.check` rule (which requires a plain-RC certificate `ixcc/rc-cert/2` or
`ixcc/rc-opt-cert/1` to certify written contracts). Instant `O(fir.size)` no-op when
no written contracts are present. -/
def verifyWrittenContractsForZeroRc (front : ProducedFir) : Except Err Unit :=
  (Own.Plain.writtenHonouredE front.enrichedFir .leaf .leaf).mapError fun message =>
    { stage := .cert, code := "assert.contract.written", message }

/-- Policy selected by `--rc auto` on an already-produced `ProducedFir`: routes programs
carrying enforced written `@borrowed`/`@unique` contracts to `.plainRc` (so they emit a
verified `ixcc/rc-cert/2` / `ixcc/rc-opt-cert/1` certificate rather than an uncertified
zero-RC/immortal certificate), and otherwise delegates to `Own.Plain.selectRcPolicyForSrc`. -/
def autoPolicy (front : ProducedFir) : Own.Plain.RcPolicy :=
  if Own.Plain.writtenHonoured front.enrichedFir .leaf .leaf then
    Own.Plain.selectRcPolicyForSrc front.src front.fir
  else
    .plainRc

/-- Finish a zero-RC (`ixcc/cert/1`) certificate from an already-produced `ProducedFir`,
refusing fail-closed (`assert.contract.written`) if `front` carries violated written
`@borrowed`/`@unique` contracts. -/
def finishZeroRcCert (cfg : Config) (front : ProducedFir) : Except Err Recheck.Produced := do
  verifyWrittenContractsForZeroRc front
  let C := Cfg.lower (Own.immortal front.rawFir)
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the Phase 1 Rt.lower path requires DR3/DR4 Rt.lowerRep" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let (xv, _) ← (Xv.Select.runFor cfg.isa lowered.program).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer cfg.env xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts lowered.reps cfg.env).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  -- the certificate as the verifier reads it: its file, read back (`Recheck.Cert.readBack`)
  let built : Recheck.Cert := { table := front.tableCert, relevance := front.relevance, mid := front.mid,
                                alloc := r.outs, frames := layouts, order, allowRbp := cfg.env.allowRbp }
  let ⟨bytes, cert, read⟩ ← Recheck.Cert.readBack built
  pure { cert, bytes, read, tableDiags := front.tableDiags, tableStats := front.tableStats
         fires := front.fires, stages := front.stages, alloc := r.outcomes
         wordHints := front.wordHints }

/-- Finish a plain-RC (`ixcc/rc-cert/2`) certificate directly from an already-produced
`ProducedFir` (unified 12/12 array-aware dispatch: array-using programs lower through
`Own.Plain.Live.liveMapArr` + `Cfg.Rc.Public.lowerUnifiedAuto`, while array-free programs follow
the exact byte-identical liveness/FBIP path). -/
def finishPlainRcCert (cfg : Config) (front : ProducedFir) : Except Err Produced :=
  withPlainRcProposal front fun own ownP =>
    if front.fir.hasArrPrim then finishPlainRcArrayWith cfg front own ownP
    else finishPlainRcWith cfg front own (some ownP)

/-- Single-pass RC certificate producer with allocation outcomes and contract-aware
`Own.Plain.Program`. -/
def produceWith (cfg : Config) (input : Recheck.Input) : Except Err Produced := do
  let cfg := cfg.forInput input
  let front ← produceFir cfg input (nativeArrays := true)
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

/-- The front the plain-RC finishers start from, given a front shared with the zero-RC route
(`--rc auto`): `front` itself when its table already lowers `Array` natively, or when the two
tables agree (an accepted array primitive already adds `Array.mk`'s entry; a closure without the
`Array.mk` pin has none to add); otherwise the front rebuilt with `nativeArrays`, as `--rc on`
builds it (`produceWith`), so an array-free program's `Array` result is a native array that the
plain-RC readback observes. -/
def plainFront (cfg : Config) (input : Recheck.Input) (front : ProducedFir) :
    Except Err ProducedFir :=
  if front.nativeArrays || !front.tableStats.arrayAccepted.isEmpty ||
      front.src.known.arrayMk.isNone then pure front
  else produceFir cfg input (nativeArrays := true)

/-- The plain-RC certificate for an already-produced front end (`plainFront`), its replay
(`RcReplay.runUnified`), and decoded Ixon v5 `DefAsserts` enforcement. -/
def producePlain (cfg : Config) (input : Recheck.Input) (front : ProducedFir) :
    Except Err (Produced × Artifact) := do
  let front ← plainFront cfg input front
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
  match autoPolicy front with
  | .zeroRc =>
    let (p, artifact) ← produceImmortal cfg input front
    return .zeroRc p.cert artifact p.alloc
  | .plainRc =>
    match producePlain cfg input front with
    | .ok (p, artifact) => return .plainRc p.cert artifact p.alloc
    | .error reason =>
      if !Own.Plain.writtenHonoured front.enrichedFir .leaf .leaf ||
          reason.code.startsWith "assert." then
        throw reason
      let (p, artifact) ← produceImmortal cfg input front
      return .immortal p.cert artifact p.alloc reason

/-- Policy-aware compiler from raw closure bytes and a typed sidecar. -/
def compileAutoHints (cfg : Config) (bytes : ByteArray) (hints : Src.Hints)
    (roots : List String := []) : Except Err AutoCompiled := do
  produceAuto cfg (← Recheck.ingressHints bytes hints roots)

/-- `compileAutoHints` over the sidecar's JSON text (`Recheck.hintsOfJson`). -/
def compileAuto (cfg : Config) (bytes : ByteArray) (equations : Lean.Json)
    (roots : List String := []) : Except Err AutoCompiled := do
  compileAutoHints cfg bytes (← Recheck.hintsOfJson equations) roots

/-- Project an `RcReplay.Artifact` to `Recheck.Artifact` for CLI reporting (`--dump-ir`,
`--signatures`, `--stats`). -/
def Artifact.toRecheckArtifact (c : Cert) (a : Artifact) : Except Err Recheck.Artifact := do
  let xv ← (Xv.Select.selectFor a.isa a.front.lowered.program).mapError Err.ofSelect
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
`Cfg.Rc.Public.lowerUnifiedAuto`). -/
def produceArrFir (cfg : Config) (fir : Fir.Program)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err (ArrFirCert × ArrFirArtifact) := do
  let ownP :=
    if fir.hasArrPrim then
      (ArrLive.proposeArrOwn fir).2.2.2
    else
      let (bodies, borrows, uniqs) := Own.Plain.Live.liveMapFull fir
      Own.Plain.Certificate.proposalFull fir bodies borrows uniqs
  checkProposalFits ownP
  let front ← runArrFirFront cfg fir ownP ll
  let rcEnv := front.env cfg.env
  let (xv, _) ← (Xv.Select.runFor cfg.isa front.lowered.program).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames front.reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let cert : ArrFirCert := { own := ownP, alloc := allocated.outs, frames, order }
  let artifact ← runArrFir cfg fir cert ll
  return (cert, artifact)

/-- Produce and independently recheck a certified RC certificate and ELF artifact directly from
an `Anf.Program` via `Fir.lowerArr` → `Own.Plain.Sink.run` → `produceArrFir` (`runArrFir`). -/
def produceArrAnf (cfg : Config) (anf : Anf.Program)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err (Fir.Program × ArrFirCert × ArrFirArtifact) := do
  let rawFir ← (Fir.lowerArr anf).mapError Err.ofFir
  let fir := Own.Plain.FirOpt.run cfg.copyGate rawFir
  let (cert, artifact) ← produceArrFir cfg fir ll
  return (fir, cert, artifact)

/-- Unified front-end producer using `Fir.lowerArr` (identical to `produceFir`). -/
def produceFirUnified (cfg : Config) (inp : Recheck.Input) : Except Err ProducedFir :=
  produceFir cfg inp

/-- Unified plain-RC certificate finisher: dispatches array-free programs identically to
`finishPlainRcCert` (100% byte-identical), and uses `ArrLive.placeArrMap` +
`Cfg.Rc.Public.lowerUnifiedAuto` on array-using programs. -/
def finishPlainRcUnifiedCert (cfg : Config) (front : ProducedFir)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err Produced :=
  withPlainRcProposal front fun own ownP =>
    if front.fir.hasArrPrim then finishPlainRcArrayWith cfg front own ownP ll
    else finishPlainRcWith cfg front own (some ownP)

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
`Own.Plain.Program` and its ownership proposal. -/
def produceContractOwn (front : ProducedFir) :
    Except Err (Own.Plain.Program × Own.Plain.Certificate.Proposal) := do
  let enriched := front.enrichedFir
  (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal enriched).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let (bodies, borrows, uniqs) :=
    if enriched.hasArrPrim then Own.Plain.Live.liveMapArr enriched
    else Own.Plain.Live.liveMapFull enriched
  let ownP := Own.Plain.Certificate.proposalFull enriched bodies borrows uniqs
  match Own.Plain.Certificate.admitContractHonoured enriched ownP with
  | .ok admitted => pure (admitted, ownP)
  | .error e =>
    let (bBodies, bBorrows) :=
      if enriched.hasArrPrim then Own.Plain.Live.liveMapWithArr enriched
      else Own.Plain.Live.liveMapWith enriched
    let bP := Own.Plain.Certificate.proposalWith bBodies bBorrows
    match Own.Plain.Certificate.admitContractHonoured enriched bP with
    | .ok admitted => pure (admitted, bP)
    | .error _ => throw { stage := .cert, code := "own.plain", message := e }

/-- Produce and check a contract-honouring deep-uniqueness ownership proposal (`liveMapDeep` +
`checkDeepOwnedHonoured`, O1 + O2) for `front`, statically eliding mode-discharged RC/COW
operations via `Own.Plain.ModeElide.elideModeMap` whenever the elided bodies pass
`checkDeepOwnedHonoured` (preserving `eraseCode` unconditionally by `erase_elideModeCode`). -/
def produceDeepContractOwn (front : ProducedFir) :
    Except Err (Own.Plain.Program × Own.Plain.DunSigs ×
      Src.NatMap Own.Plain.JUniq × Src.NatMap Own.Plain.JDun) := do
  let enriched := front.enrichedFir
  let (bodies, borrows, uniqs, duns, jUniqsMap, jDunsMap) := Own.Plain.Live.liveMapDeep enriched
  unless Own.Plain.checkDeepOwnedHonoured enriched bodies borrows uniqs duns jUniqsMap jDunsMap do
    match Own.Plain.writtenHonouredE enriched borrows uniqs with
    | .error e => throw { stage := .cert, code := "own.plain", message := s!"own.cert.check: {e}" }
    | .ok () =>
      throw { stage := .cert, code := "own.plain",
              message := "own.cert.check: deep-uniqueness ownership proposal refused" }
  let elided := Own.Plain.ModeElide.elideModeMap enriched bodies borrows uniqs duns
    jUniqsMap jDunsMap
  let finalBodies :=
    if Own.Plain.checkDeepOwnedHonoured enriched elided borrows uniqs duns jUniqsMap jDunsMap then
      elided
    else
      bodies
  return ({ source := enriched, bodies := finalBodies, borrows, uniqs }, duns, jUniqsMap, jDunsMap)

/-- Full W2-I mode-checked and RC-elided ownership proposal (`ModeElide.elideAndVerifyModeProgram`
+ optional `ModeLower.checkModeProgram` against `modeSigs?`). -/
def produceModeContractOwn (front : ProducedFir)
    (asserts : Src.NatMap Ixon.DefAsserts := .leaf)
    (regionMap : Src.NatMap Src.NatSet := .leaf)
    (modeSigs? : Option Own.ModeLower.ModeSigMap := none)
    (natCells : Bool := false) (strictNoReuse : Bool := false) :
    Except Err (Own.Plain.Program × Own.Plain.ModeElide.RcStats × Own.Plain.DunSigs ×
      Src.NatMap Own.Plain.JUniq × Src.NatMap Own.Plain.JDun) := do
  let enriched := front.enrichedFir
  let (bodies, borrows, uniqs, duns, jUniqsMap, jDunsMap) := Own.Plain.Live.liveMapDeep enriched
  let (elided, stats) ←
    (Own.Plain.ModeElide.elideAndVerifyModeProgram enriched bodies asserts borrows uniqs duns
      jUniqsMap jDunsMap regionMap natCells strictNoReuse).mapError fun e =>
        { stage := .cert, code := "own.mode", message := s!"{e}" }
  if let some sigs := modeSigs? then
    (Own.ModeLower.checkModeProgram enriched elided sigs).mapError fun e =>
      { stage := .cert, code := "own.mode", message := s!"{e}" }
  unless Own.Plain.checkDeepOwnedHonoured enriched elided borrows uniqs duns jUniqsMap jDunsMap
      natCells do
    throw { stage := .cert, code := "own.plain",
            message := "own.cert.check: mode-elided ownership proposal refused" }
  return ({ source := enriched, bodies := elided, borrows, uniqs }, stats, duns, jUniqsMap, jDunsMap)

end IxCC.Recheck.RcReplay
