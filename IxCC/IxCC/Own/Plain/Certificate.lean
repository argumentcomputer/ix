import IxCC.Own.Plain.Check
import IxCC.Own.Plain.Owned
import IxCC.Own.Plain.Auto
import IxCC.Src.Hints
import IxCC.Anf.Budget

set_option autoImplicit false
namespace IxCC.Own.Plain.Certificate

def format : String := "ixcc/own-plain/1"
def formatV2 : String := "ixcc/own-plain/2"
def formatV3 : String := "ixcc/own-plain/3"
def maxDepth : Nat := 4096

/-- **The big-`Nat` mode's format** (`natCells`): v3's fields (body map, borrows, uniqueness
signatures) under its own tag, written only for a program compiled in the mode, whose map the checker
judges with `checkOwned … (natCells := true)`. A default-mode certificate keeps the three tags above.
The tag is the only place a verifier learns the mode, and only admission reads it. Until the
machine-level theorem at `true` exists no verifier admits it: `decodeFull` refuses the `natCells`
format, so `admit` and `admitContract` refuse it (`admit_natCells`, `admitContract_natCells`), and with
them every replay of a plain-RC certificate (`Recheck.RcReplay.runUnified_natCells` and its siblings).
`proposalNatCells` makes it and the mode's own admission `admitNatCells` reads it; no verifier
calls `admitNatCells`. -/
def formatNatCells : String := "ixcc/own-plain/nat-cells/1"

def ctorIndexOf (ctors : List Lam.CtorInfo) (key : Key.CtorKey) : Nat :=
  ((ctors.zipIdx.find? fun p => p.1.key == key).map (·.2)).getD 0

/-! ## The typed certificate

`Proposal` is the ownership certificate as data, read without the program it annotates: one
annotation tree per function body (`Skel`), the borrow and uniqueness signatures, and the
envelope's format. The Fir parts of a body (bound right-hand sides, constructor infos, branch keys,
join parameters) are not carried: `bodyMap?` takes them from the program while it checks that the
annotation tree and the program's control tree have the same shape. -/

/-- The envelope tags a certificate can carry. -/
inductive Format where
  | v1
  | v2
  | v3
  | natCells
  deriving DecidableEq, Inhabited, Repr

def Format.tag : Format → String
  | .v1 => format
  | .v2 => formatV2
  | .v3 => formatV3
  | .natCells => formatNatCells

/-- One step of a flat straight-line `"seq"` block. `ci` indexes the program's constructor list. -/
inductive Step where
  | act (a : Action)
  | bind
  | reset (s : Nat) (x : Fir.Var) (ci : Nat) (fields : List (Option Fir.Var)) (uniq : Bool)
  | reuse (s : Nat) (uniq : Bool)
  | dropSlot (s : Nat)
  | ensureUnique
  deriving Inhabited

/-- The ownership annotation of one function body, node for node over the body's control tree. -/
inductive Skel where
  | seq (steps : List Step) (tail : Skel)
  | act (a : Action) (k : Skel)
  | bind (k : Skel)
  | reset (s : Nat) (x : Fir.Var) (ci : Nat) (fields : List (Option Fir.Var)) (uniq : Bool) (k : Skel)
  | reuse (s : Nat) (uniq : Bool) (k : Skel)
  | dropSlot (s : Nat) (k : Skel)
  | ensureUnique (k : Skel)
  | join (captured : List Nat) (body k : Skel)
  | jump
  | case (alts : List Skel) (dflt : Option Skel)
  | ret
  | tail
  | trap

instance : Inhabited Skel := ⟨.trap⟩

/-- The annotation of every function, on the program's function-map trie. -/
inductive SkelMap where
  | leaf
  | node (value : Option Skel) (zero one : SkelMap)
  deriving Inhabited

/-- **The typed ownership certificate.** For `v1` the signatures are ignored (empty), for `v2` the
uniqueness signatures are; `natCells` is the big-`Nat` mode's tag, which only `admitNatCells` accepts. -/
structure Proposal where
  format : Format
  bodies : SkelMap
  borrows : BorrowSigs := .leaf
  uniqs : UniqSigs := .leaf
  deriving Inhabited

/-- Decoded prefix step inside a flat `"seq"` block. -/
inductive SeqStep where
  | act (a : Action)
  | bind (x : Fir.Var) (r : Fir.Rhs)
  | reset (s : Nat) (x : Fir.Var) (ctor : Fir.CtorInfo) (fields : List (Option Fir.Var)) (uniq : Bool)
  | reuse (x : Fir.Var) (s : Nat) (ctor : Fir.CtorInfo) (args : List Fir.Arg) (uniq : Bool)
  | dropSlot (s : Nat)
  | ensureUnique (dst src : Fir.Var)

/-- Reconstruct a `Code` chain from reversed decoded `SeqStep`s and a tail (O(1) stack). -/
def applySeqSteps (revSteps : List SeqStep) (tail : Code) : Code :=
  revSteps.foldl (fun acc st =>
    match st with
    | .act a => .act a acc
    | .bind x r => .bind x r acc
    | .reset s x c fs u => .reset s x c fs u acc
    | .reuse x s c args u => .reuse x s c args u acc
    | .dropSlot s => .dropSlot s acc
    | .ensureUnique dst src => .ensureUnique dst src acc) tail

/-- The constructor info of the program's constructor `ci`. -/
def ctorAt (ctors : List Lam.CtorInfo) (ci : Nat) : Except String Fir.CtorInfo := do
  let some lamCtor := ctors[ci]? | throw s!"own.cert.reset: unknown ctor index {ci}"
  let some info := Fir.CtorInfo.ofKey ctors lamCtor.key |
    throw s!"own.cert.reset: missing ctor info for index {ci}"
  return info

/-- Check the flat step list of a `"seq"` node against `source` (tail-recursive, O(1) stack). -/
def decodeSeqStepsAux (ctors : List Lam.CtorInfo) :
    List Step → Fir.Code → List SeqStep → Except String (List SeqStep × Fir.Code)
  | [], source, acc => pure (acc, source)
  | step :: rest, source, acc =>
    match step, source with
    | .bind, .bind x r next =>
      decodeSeqStepsAux ctors rest next (.bind x r :: acc)
    | .ensureUnique, .bind dst (.arg (.var src)) next =>
      decodeSeqStepsAux ctors rest next (.ensureUnique dst src :: acc)
    | .act a, source =>
      decodeSeqStepsAux ctors rest source (.act a :: acc)
    | .reset s x ci fs u, source => do
      let info ← ctorAt ctors ci
      decodeSeqStepsAux ctors rest source (.reset s x info fs u :: acc)
    | .reuse s u, .bind x (.ctor c args) next =>
      decodeSeqStepsAux ctors rest next (.reuse x s c args u :: acc)
    | .dropSlot s, source =>
      decodeSeqStepsAux ctors rest source (.dropSlot s :: acc)
    | _, _ => throw "own.cert.shape: source and ownership control trees differ"

mutual
/-- The ownership code a certificate body proposes for `source`: the annotation tree filled with
the source's Fir parts, refused unless the two control trees have the same shape. -/
def code? (ctors : List Lam.CtorInfo := []) : Nat → Skel → Fir.Code → Except String Code
  | 0, _, _ => throw "own.cert.depth: decoding depth exhausted"
  | fuel + 1, sk, source =>
    match sk, source with
    | .seq steps tl, source => do
      let (revSteps, srcTail) ← decodeSeqStepsAux ctors steps source []
      return applySeqSteps revSteps (← code? ctors fuel tl srcTail)
    | .act a k, source => return .act a (← code? ctors fuel k source)
    | .bind k, .bind x r next => return .bind x r (← code? ctors fuel k next)
    | .reset s x ci fs u k, source => do
      let info ← ctorAt ctors ci
      return .reset s x info fs u (← code? ctors fuel k source)
    | .reuse s u k, .bind x (.ctor c args) next =>
      return .reuse x s c args u (← code? ctors fuel k next)
    | .dropSlot s k, source => return .dropSlot s (← code? ctors fuel k source)
    | .ensureUnique k, .bind dst (.arg (.var src)) next =>
      return .ensureUnique dst src (← code? ctors fuel k next)
    | .join captured b k, .jp label params rec body next =>
      return .jp label params captured rec (← code? ctors fuel b body) (← code? ctors fuel k next)
    | .jump, .jmp j as => return .jmp j as
    | .case branches fallback, .case x alts dflt =>
      return .case x (← alternatives? ctors fuel branches alts) (← optional? ctors fuel fallback dflt)
    | .ret, .ret a => return .ret a
    | .tail, .tcall f as => return .tcall f as
    | .trap, .trap => return .trap
    | _, _ => throw "own.cert.shape: source and ownership control trees differ"
def alternatives? (ctors : List Lam.CtorInfo := []) : Nat → List Skel → List Fir.Alt → Except String (List Alt)
  | _, [], [] => pure []
  | fuel + 1, sk :: sks, .mk key body :: bs => do
    return .mk key (← code? ctors fuel sk body) :: (← alternatives? ctors fuel sks bs)
  | 0, _, _ => throw "own.cert.depth: alternative decoding depth exhausted"
  | _, _, _ => throw "own.cert.alternatives: missing or extra branch"
def optional? (ctors : List Lam.CtorInfo := []) : Nat → Option Skel → Option Fir.Code → Except String (Option Code)
  | _, none, none => pure none
  | fuel + 1, some sk, some body => do return some (← code? ctors fuel sk body)
  | 0, _, _ => throw "own.cert.depth: optional decoding depth exhausted"
  | _, _, _ => throw "own.cert.default: mismatched default branch"
end

/-! ## The proposal of a body map

`skelOf` is the annotation tree of an ownership body: its steps and control nodes without the Fir
parts, which `code?` takes back from the program. A run of straight-line steps becomes one `.seq`
block, on which `code?` spends one unit of depth fuel whatever the run's length. -/

/-- The block of the steps `revSteps` (in reverse) before `tl`: `tl` itself when there are none. -/
def withSteps (revSteps : List Step) (tl : Skel) : Skel :=
  if revSteps.isEmpty then tl else .seq revSteps.reverse tl

mutual
/-- The annotation tree of `c`, after the straight-line steps `acc` (in reverse) of its block. -/
def skelAcc (ctors : List Lam.CtorInfo) (acc : List Step) : Code → Skel
  | .act a k => skelAcc ctors (.act a :: acc) k
  | .bind _ _ k => skelAcc ctors (.bind :: acc) k
  | .reset s x ctor fields uniq k =>
    skelAcc ctors (.reset s x (ctorIndexOf ctors ctor.key) fields uniq :: acc) k
  | .reuse _ s _ _ uniq k => skelAcc ctors (.reuse s uniq :: acc) k
  | .dropSlot s k => skelAcc ctors (.dropSlot s :: acc) k
  | .ensureUnique _ _ k => skelAcc ctors (.ensureUnique :: acc) k
  | .jp _ _ captured _ b k => withSteps acc (.join captured (skelAcc ctors [] b) (skelAcc ctors [] k))
  | .jmp .. => withSteps acc .jump
  | .case _ alts dflt => withSteps acc (.case (skelsOf ctors alts) (optSkelOf ctors dflt))
  | .ret .. => withSteps acc .ret
  | .tcall .. => withSteps acc .tail
  | .trap => withSteps acc .trap

def skelsOf (ctors : List Lam.CtorInfo) : List Alt → List Skel
  | [] => []
  | .mk _ b :: bs => skelAcc ctors [] b :: skelsOf ctors bs

def optSkelOf (ctors : List Lam.CtorInfo) : Option Code → Option Skel
  | none => none
  | some c => some (skelAcc ctors [] c)
end

/-- The annotation tree of an ownership body; `ctors` numbers the constructors of `reset`. -/
def skelOf (ctors : List Lam.CtorInfo) (c : Code) : Skel := skelAcc ctors [] c

/-- The annotation trees of a body map, on the same function-map trie. -/
def skelMapOf (ctors : List Lam.CtorInfo) : Src.NatMap Code → SkelMap
  | .leaf => .leaf
  | .node v z o => .node (v.map (skelOf ctors)) (skelMapOf ctors z) (skelMapOf ctors o)

def bodyMap? (ctors : List Lam.CtorInfo := []) : Nat → SkelMap → Src.NatMap Fir.Fun → Except String (Src.NatMap Code)
  | 0, _, _ => throw "own.cert.depth: function-map decoding depth exhausted"
  | fuel + 1, m, source =>
    match m, source with
    | .leaf, .leaf => return .leaf
    | .node value zero one, .node fd zs os => do
      let body ← optional? ctors fuel value (fd.map (·.body))
      return .node body (← bodyMap? ctors fuel zero zs) (← bodyMap? ctors fuel one os)
    | _, _ => throw "own.cert.functions: complete source and candidate map shapes differ"

def hasReuseMap (bodies : Src.NatMap Code) : Bool :=
  bodies.toList.any fun (_, c) => 0 < slotBound c

/-- The borrow signatures with at least one borrowed parameter, the ones a proposal carries. -/
def keptBorrows (borrows : BorrowSigs) : BorrowSigs :=
  (borrows.toList.filter fun (_, bs) => bs.any id).foldl (fun m (f, bs) => m.insert f bs) .leaf

/-- The uniqueness signatures with a unique parameter or result, the ones a proposal carries. -/
def keptUniqs (uniqs : UniqSigs) : UniqSigs :=
  (uniqs.toList.filter fun (_, (us, retU)) => us.any id || retU).foldl
    (fun m (f, u) => m.insert f u) .leaf

/-- The `v1` proposal of a body map: bodies only. -/
def proposal (bodies : Src.NatMap Code) : Proposal :=
  { format := .v1, bodies := skelMapOf [] bodies }

/-- The proposal of a body map with borrow signatures: `v2` when a parameter is borrowed, `v1`
otherwise. -/
def proposalWith (bodies : Src.NatMap Code) (borrows : BorrowSigs) : Proposal :=
  if borrows.toList.any (fun p => p.2.any id) then
    { format := .v2, bodies := skelMapOf [] bodies, borrows := keptBorrows borrows }
  else
    proposal bodies

/-- The proposal of a body map with borrow and uniqueness signatures: `v3` when a body reuses a
cell or a signature is unique, `proposalWith` otherwise. -/
def proposalFull (F : Fir.Program) (bodies : Src.NatMap Code) (borrows : BorrowSigs)
    (uniqs : UniqSigs) : Proposal :=
  if hasReuseMap bodies || uniqs.toList.any (fun p => p.2.1.any id || p.2.2) then
    { format := .v3, bodies := skelMapOf F.ctors bodies, borrows := keptBorrows borrows
      uniqs := keptUniqs uniqs }
  else
    proposalWith bodies borrows

/-- The big-`Nat` mode's proposal for a map placed in the mode: `v3`'s parts under the `natCells`
format, whatever the map holds (the format, not the content, carries the mode). -/
def proposalNatCells (F : Fir.Program) (bodies : Src.NatMap Code) (borrows : BorrowSigs)
    (uniqs : UniqSigs) : Proposal :=
  { format := .natCells, bodies := skelMapOf F.ctors bodies, borrows := keptBorrows borrows
    uniqs := keptUniqs uniqs }

/-- Whether a certificate carries the big-`Nat` mode's tag. -/
def isNatCells (p : Proposal) : Bool := p.format == .natCells

/-! ## The check against the program -/

def decode (F : Fir.Program) (p : Proposal) : Except String (Src.NatMap Code) :=
  match p.format with
  | .v1 => bodyMap? F.ctors maxDepth p.bodies F.funs
  | _ => throw "own.cert.version: unsupported wire format"

def decodeWith (F : Fir.Program) (p : Proposal) : Except String (Src.NatMap Code × BorrowSigs) :=
  match p.format with
  | .v1 => return (← bodyMap? F.ctors maxDepth p.bodies F.funs, .leaf)
  | .v2 => return (← bodyMap? F.ctors maxDepth p.bodies F.funs, p.borrows)
  | _ => throw "own.cert.version: unsupported wire format"

def decodeFull (F : Fir.Program) (p : Proposal) :
    Except String (Src.NatMap Code × BorrowSigs × UniqSigs) :=
  match p.format with
  | .v1 => return (← bodyMap? F.ctors maxDepth p.bodies F.funs, .leaf, .leaf)
  | .v2 => return (← bodyMap? F.ctors maxDepth p.bodies F.funs, p.borrows, .leaf)
  | .v3 => return (← bodyMap? F.ctors maxDepth p.bodies F.funs, p.borrows, p.uniqs)
  | .natCells => throw "own.cert.version: unsupported wire format"

/-- The decoder of the big-`Nat` mode: it reads only the `natCells` tag, so no default-mode certificate
is ever judged in the mode, as `decodeFull` judges no `natCells` one in the default mode. -/
def decodeNatCells (F : Fir.Program) (p : Proposal) :
    Except String (Src.NatMap Code × BorrowSigs × UniqSigs) :=
  match p.format with
  | .natCells => return (← bodyMap? F.ctors maxDepth p.bodies F.funs, p.borrows, p.uniqs)
  | _ => throw "own.cert.version: not the big-Nat mode's wire format"

/-! ## The captured-work budget

The ownership checker takes, at each jump, one token of every variable the target join captures,
and at each declaration walks the captured list; a join may capture its whole lexical scope and be
jumped to from every branch, so its work is not linear in the certificate. Admission first sums
that work over the decoded map (a linear walk; `capturedCode` resolves a jump's target as the
checker's `Δ` does) and refuses a certificate past `budget` (by default `capturedBudget F`)
before the checker runs. A refusal is policy, not soundness: acceptance is monotone in the budget
(`admit_mono`). `RcReplay.runFrontUnified` runs the checker twice more on the admitted map
(`checkScopedProgramAuto`, `Public.lowerUnifiedAuto`); their bound rests on `admit` having run first on the same
certificate (`RcReplay.runFrontUnified_budget`). -/

mutual
/-- Captured work of one body, accumulated in `acc`; `Δ` maps the joins in scope to the length of
their captured lists. -/
def capturedCode (Δ : Src.NatMap Nat) (acc : Nat) : Code → Nat
  | .act _ k => capturedCode Δ acc k
  | .bind _ _ k => capturedCode Δ acc k
  | .reset _ _ _ _ _ k => capturedCode Δ acc k
  | .reuse _ _ _ _ _ k => capturedCode Δ acc k
  | .dropSlot _ k => capturedCode Δ acc k
  | .ensureUnique _ _ k => capturedCode Δ acc k
  | .jp j _ captured rec body k =>
    let n := captured.length
    capturedCode (Δ.insert j n) (capturedCode (if rec then Δ.insert j n else Δ) (acc + n) body) k
  | .jmp j _ => acc + Δ.getD j 0
  | .case _ alts dflt => capturedOpt Δ (capturedAlts Δ acc alts) dflt
  | .ret _ => acc
  | .tcall .. => acc
  | .trap => acc
def capturedAlts (Δ : Src.NatMap Nat) (acc : Nat) : List Alt → Nat
  | [] => acc
  | .mk _ body :: rest => capturedAlts Δ (capturedCode Δ acc body) rest
def capturedOpt (Δ : Src.NatMap Nat) (acc : Nat) : Option Code → Nat
  | none => acc
  | some c => capturedCode Δ acc c
end

/-- The captured work of a whole body map: the sum over its bodies. -/
def capturedWork (bodies : Src.NatMap Code) : Nat :=
  bodies.toList.foldl (fun acc (_, body) => capturedCode .leaf acc body) 0

def checkBudget (budget : Nat) (bodies : Src.NatMap Code) : Except String Unit :=
  let work := capturedWork bodies
  if work ≤ budget then .ok ()
  else .error s!"own.cert.budget: the ownership certificate makes the checker take {work} captured tokens (jumps and join declarations), past the limit {budget} (capturedBudget)"

theorem checkBudget_ok {budget : Nat} {bodies : Src.NatMap Code} :
    checkBudget budget bodies = .ok () ↔ capturedWork bodies ≤ budget := by
  simp only [checkBudget]
  split <;> simp_all

/-- The source program's nodes: the sum of its function bodies' sizes. -/
def sourceNodes (F : Fir.Program) : Nat :=
  F.funs.toList.foldl (fun acc (_, fd) => acc + fd.body.size) 0

/-- **The captured-work budget of a certificate for `F`**: `Anf.maxCapturedWork` plus
`Anf.capturedWorkPerNode` for each source node. The bound is linear in the program checked, not a
constant, so the checker's time on an admitted certificate grows with the program (at most the
captured tokens per node above, times the nodes). -/
def capturedBudget (F : Fir.Program) : Nat :=
  Anf.maxCapturedWork + Anf.capturedWorkPerNode * sourceNodes F

/-! ## The parameter total

A function's parameters and a join point's cost no Anf node (a join counts one node whatever its
arity), so the node budgets do not bound them; but the source-domain check (`programDomain`,
`contractProgramDomain`: `freshSet` and `insertVars` over every parameter list) and the ownership
checker (a token for each parameter at every entry) walk every one, and the plain-RC verifier runs
both three times. Admission first counts them (a linear walk over the program) and refuses a
program past `params` (by default `Anf.maxParamTotal`) before it decodes the certificate;
`Recheck.runWithContracts` does the same before its domain check. A refusal is policy, not
soundness: acceptance is monotone in the limit (`admit_params_mono`). -/

mutual
/-- The parameters of the join points one body declares, added to `acc`. -/
def joinParamsCode (acc : Nat) : Fir.Code → Nat
  | .bind _ _ k => joinParamsCode acc k
  | .jp _ ps _ b k => joinParamsCode (joinParamsCode (acc + ps.length) b) k
  | .jmp .. => acc
  | .case _ alts dflt => joinParamsOpt (joinParamsAlts acc alts) dflt
  | .ret _ => acc
  | .tcall .. => acc
  | .trap => acc
def joinParamsAlts (acc : Nat) : List Fir.Alt → Nat
  | [] => acc
  | .mk _ body :: rest => joinParamsAlts (joinParamsCode acc body) rest
def joinParamsOpt (acc : Nat) : Option Fir.Code → Nat
  | none => acc
  | some c => joinParamsCode acc c
end

/-- The parameter total of a program: over its numbered functions (those `programDomain` checks),
each one's parameters and those of the join points its body declares. -/
def paramTotal (F : Fir.Program) : Nat :=
  (List.range F.size).foldl (fun acc f =>
    match F.fun? f with
    | none => acc
    | some fd => joinParamsCode (acc + fd.params.length) fd.body) 0

def checkParamTotal (limit : Nat) (F : Fir.Program) : Except String Unit :=
  let total := paramTotal F
  if total ≤ limit then .ok ()
  else .error s!"own.cert.params: the program has {total} parameters (of its functions and join points together), past the limit {limit} (Anf.maxParamTotal)"

theorem checkParamTotal_ok {limit : Nat} {F : Fir.Program} :
    checkParamTotal limit F = .ok () ↔ paramTotal F ≤ limit := by
  simp only [checkParamTotal]
  split <;> simp_all

/-- The refusal of a map the checker does not accept: the checker's first reason when the source
is in the domain and its pins are sound, the domain refusal otherwise. Computed only on refusal. -/
def checkRefusal (domain : Bool) (F : Fir.Program) (bodies : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) : String :=
  match domain && checkBoolPins F && borrowsValid F borrows && uniqsValid F borrows uniqs,
      checkMapE F bodies borrows uniqs with
  | true, .error e => s!"own.cert.check: ownership proposal refused: {e}"
  | _, _ => "own.cert.check: ownership proposal or source domain refused"

/-- **Certificate admission.** The program must be within the parameter total (checked first, from
the program alone), the decoded map within the captured-work budget (linear), and the map accepted
by the ownership checker, which judges any placement of `inc`/`dec`, `@[borrowed]`, `reset`/`reuse`,
and `@[unique]` signatures (`Own.Plain.checkOwned`). -/
def admit (F : Fir.Program) (p : Proposal) (budget : Nat := capturedBudget F)
    (params : Nat := Anf.maxParamTotal) : Except String Program := do
  checkParamTotal params F
  let (bodies, borrows, uniqs) ← decodeFull F p
  checkBudget budget bodies
  if checkOwnedAuto F bodies borrows uniqs then return { source := F, bodies, borrows, uniqs }
  else throw (checkRefusal (programDomain F) F bodies borrows uniqs)

/-- Contract-aware certificate admission: the same, with the checker's contract-aware domain
(`checkContractOwnedAuto`), admitting all frontend binder and let contract annotations (`0`, `1`,
`&`, `*`, `!`, `~`, `let borrow`) and array-free deep uniqueness. -/
def admitContract (F : Fir.Program) (p : Proposal) (budget : Nat := capturedBudget F)
    (params : Nat := Anf.maxParamTotal) : Except String Program := do
  checkParamTotal params F
  let (bodies, borrows, uniqs) ← decodeFull F p
  checkBudget budget bodies
  if checkContractOwnedAuto F bodies borrows uniqs then return { source := F, bodies, borrows, uniqs }
  else throw (checkRefusal (contractProgramDomain F) F bodies borrows uniqs)

/-- **Certificate admission in the big-`Nat` mode** (`formatNatCells`): `admit`'s steps with the
mode's decoder (`decodeNatCells`) and the ownership checker in the mode
(`checkOwnedAuto … (natCells := true)`: a `Nat` primitive reads its operands and returns an owned,
statically unique result). `admit` and every verifier keep refusing the tag (`admit_natCells`). -/
def admitNatCells (F : Fir.Program) (p : Proposal) (budget : Nat := capturedBudget F)
    (params : Nat := Anf.maxParamTotal) : Except String Program := do
  checkParamTotal params F
  let (bodies, borrows, uniqs) ← decodeNatCells F p
  checkBudget budget bodies
  if checkOwnedAuto F bodies borrows uniqs true then return { source := F, bodies, borrows, uniqs }
  else
    match checkMapE F bodies borrows uniqs true with
    | .error e => throw s!"own.cert.check: big-Nat ownership proposal refused: {e}"
    | .ok () => throw "own.cert.check: big-Nat ownership proposal or source domain refused"

/-- Diagnostic refusal for contract-honouring admission (DO-25): reports the exact written
`@borrowed`/`@unique` contract failure when the ownership map itself is valid, otherwise falls back
to `checkRefusal`. -/
def checkContractHonouredRefusal (F : Fir.Program) (bodies : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) : String :=
  if checkContractOwned F bodies borrows uniqs then
    match writtenHonouredE F borrows uniqs with
    | .error e => s!"own.cert.check: {e}"
    | .ok () => "own.cert.check: ownership proposal or source domain refused"
  else
    checkRefusal (contractProgramDomain F) F bodies borrows uniqs

/-- Contract-aware certificate admission enforcing written `@borrowed`/`@unique` lower bounds
(`checkContractOwnedHonoured`, O1 / DO-25): refuses with a named contract diagnostic whenever a
written annotation is not satisfied by the verified `(borrows, uniqs)` signatures. -/
def admitContractHonoured (F : Fir.Program) (p : Proposal) (budget : Nat := capturedBudget F)
    (params : Nat := Anf.maxParamTotal) : Except String Program := do
  checkParamTotal params F
  let (bodies, borrows, uniqs) ← decodeFull F p
  checkBudget budget bodies
  if checkContractOwnedHonoured F bodies borrows uniqs then
    return { source := F, bodies, borrows, uniqs }
  else
    throw (checkContractHonouredRefusal F bodies borrows uniqs)

end IxCC.Own.Plain.Certificate
