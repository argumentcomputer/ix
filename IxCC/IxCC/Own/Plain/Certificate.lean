import IxCC.Own.Plain.Check
import IxCC.Own.Plain.Owned
import IxCC.Own.Plain.Auto
import IxCC.Own.Plain.Par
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

/-! ## Deterministic `workers`-way parallel `Certificate` encoding & admission -/

private def funWeight (F : Fir.Program) (f : Nat) : Nat :=
  ((F.fun? f).map (·.vars)).getD 1

/-! ### Parallel `skelMapOf` and `proposalNatCellsPar` -/

private def rebuildSkelMapAux (ctors : List Lam.CtorInfo) (res : Array (Option Skel)) :
    Src.NatMap Code → Nat → SkelMap × Nat
  | .leaf, pos => (.leaf, pos)
  | .node v z o, pos =>
    match v with
    | none =>
      let (z', p1) := rebuildSkelMapAux ctors res z pos
      let (o', p2) := rebuildSkelMapAux ctors res o p1
      (.node none z' o', p2)
    | some c =>
      let sk := match res[pos]? with | some (some s) => s | _ => skelOf ctors c
      let (z', p1) := rebuildSkelMapAux ctors res z (pos + 1)
      let (o', p2) := rebuildSkelMapAux ctors res o p1
      (.node (some sk) z' o', p2)

private theorem rebuildSkelMapAux_eq (ctors : List Lam.CtorInfo)
    (full : Array (Nat × Code)) (res : Array (Option Skel))
    (hres : ∀ (i : Nat) k c, full[i]? = some (k, c) → res[i]? = some (some (skelOf ctors c))) :
    ∀ (k w : Nat) (m : Src.NatMap Code) (acc : Array (Nat × Code)),
      Par.ArrayExtends (Par.collectKeyEntriesAux k w m acc) full →
      rebuildSkelMapAux ctors res m acc.size =
        (skelMapOf ctors m, (Par.collectKeyEntriesAux k w m acc).size)
  | _, _, .leaf, _, _ => rfl
  | k, w, .node v z o, acc, hext => by
    cases v with
    | none =>
      simp only [Par.collectKeyEntriesAux] at hext ⊢
      have hzo := Par.collectKeyEntriesAux_extends (k + w) (2 * w) o
        (Par.collectKeyEntriesAux k (2 * w) z acc)
      have hz := rebuildSkelMapAux_eq ctors full res hres k (2 * w) z acc
        (Par.arrayExtends_trans hzo hext)
      have ho := rebuildSkelMapAux_eq ctors full res hres (k + w) (2 * w) o
        (Par.collectKeyEntriesAux k (2 * w) z acc) hext
      simp only [rebuildSkelMapAux, skelMapOf, Option.map_none, hz, ho]
    | some c =>
      simp only [Par.collectKeyEntriesAux] at hext ⊢
      let acc1 := acc.push (k, c)
      have h1z := Par.collectKeyEntriesAux_extends k (2 * w) z acc1
      have hzo := Par.collectKeyEntriesAux_extends (k + w) (2 * w) o
        (Par.collectKeyEntriesAux k (2 * w) z acc1)
      have h1full := Par.arrayExtends_trans h1z (Par.arrayExtends_trans hzo hext)
      have hposLt : acc.size < acc1.size := by simp [acc1]
      have hfullAt : full[acc.size]? = some (k, c) := by
        rw [h1full.2 acc.size hposLt]
        exact Par.getElem?_push_size acc (k, c)
      have hresAt : res[acc.size]? = some (some (skelOf ctors c)) := hres acc.size k c hfullAt
      have hz := rebuildSkelMapAux_eq ctors full res hres k (2 * w) z acc1
        (Par.arrayExtends_trans hzo hext)
      have ho := rebuildSkelMapAux_eq ctors full res hres (k + w) (2 * w) o
        (Par.collectKeyEntriesAux k (2 * w) z acc1) hext
      have hsz1 : acc1.size = acc.size + 1 := by simp [acc1]
      rw [hsz1] at hz
      simp only [rebuildSkelMapAux, skelMapOf, Option.map_some, hresAt, hz, ho, acc1]

/-- Deterministic `workers`-way LPT-balanced parallel `skelMapOf`. -/
def skelMapOfPar (workers : Nat) (weight : Nat → Code → Nat) (ctors : List Lam.CtorInfo)
    (bodies : Src.NatMap Code) : SkelMap :=
  if workers ≤ 1 then skelMapOf ctors bodies
  else
    let entries := Par.collectKeyEntriesAux 0 1 bodies #[]
    if entries.size ≤ 1 then skelMapOf ctors bodies
    else
      let results := Par.parMapRangeWeighted workers
        (fun i => match entries[i]? with | some (k, c) => weight k c | none => 0)
        entries.size
        (fun i => match entries[i]? with | some (_, c) => some (skelOf ctors c) | none => none)
      (rebuildSkelMapAux ctors results bodies 0).1

theorem skelMapOf_par_eq (workers : Nat) (weight : Nat → Code → Nat) (ctors : List Lam.CtorInfo)
    (bodies : Src.NatMap Code) :
    skelMapOfPar workers weight ctors bodies = skelMapOf ctors bodies := by
  unfold skelMapOfPar
  split
  · rfl
  · dsimp only
    split
    · rfl
    · let entries := Par.collectKeyEntriesAux 0 1 bodies #[]
      rw [Par.parMapRangeWeighted_eq]
      let results := (List.range entries.size).toArray.map fun i =>
        match entries[i]? with | some (_, c) => some (skelOf ctors c) | none => none
      have hres : ∀ (i : Nat) k c, entries[i]? = some (k, c) → results[i]? = some (some (skelOf ctors c)) := by
        intro i k c hi
        have hlt : i < entries.size := (Array.getElem?_eq_some_iff.mp hi).1
        have hidx : results[i]? = some (match entries[i]? with | some (_, c) => some (skelOf ctors c) | none => none) := by
          simp [results, hlt]
        rw [hidx, hi]
      have hrb := rebuildSkelMapAux_eq ctors entries results hres 0 1 bodies #[]
        (Par.arrayExtends_refl entries)
      change (rebuildSkelMapAux ctors results bodies (#[] : Array (Nat × Code)).size).1 =
        skelMapOf ctors bodies
      rw [hrb]

/-- Deterministic `workers`-way parallel `proposalNatCells`. -/
def proposalNatCellsPar (workers : Nat) (F : Fir.Program) (bodies : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) : Proposal :=
  { format := .natCells
    bodies := skelMapOfPar workers (fun k _ => funWeight F k) F.ctors bodies
    borrows := keptBorrows borrows
    uniqs := keptUniqs uniqs }

theorem proposalNatCells_par_eq (workers : Nat) (F : Fir.Program) (bodies : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) :
    proposalNatCellsPar workers F bodies borrows uniqs =
      proposalNatCells F bodies borrows uniqs := by
  unfold proposalNatCellsPar proposalNatCells
  rw [skelMapOf_par_eq]

/-- Deterministic `workers`-way parallel `proposal`. -/
def proposalPar (workers : Nat) (bodies : Src.NatMap Code) : Proposal :=
  { format := .v1, bodies := skelMapOfPar workers (fun _ _ => 1) [] bodies }

theorem proposal_par_eq (workers : Nat) (bodies : Src.NatMap Code) :
    proposalPar workers bodies = proposal bodies := by
  unfold proposalPar proposal
  rw [skelMapOf_par_eq]

/-- Deterministic `workers`-way parallel `proposalWith`. -/
def proposalWithPar (workers : Nat) (bodies : Src.NatMap Code) (borrows : BorrowSigs) : Proposal :=
  if borrows.toList.any (fun p => p.2.any id) then
    { format := .v2, bodies := skelMapOfPar workers (fun _ _ => 1) [] bodies,
      borrows := keptBorrows borrows }
  else
    proposalPar workers bodies

theorem proposalWith_par_eq (workers : Nat) (bodies : Src.NatMap Code) (borrows : BorrowSigs) :
    proposalWithPar workers bodies borrows = proposalWith bodies borrows := by
  unfold proposalWithPar proposalWith
  split
  · rw [skelMapOf_par_eq]
  · exact proposal_par_eq workers bodies

/-- Deterministic `workers`-way parallel `proposalFull`. -/
def proposalFullPar (workers : Nat) (F : Fir.Program) (bodies : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) : Proposal :=
  if hasReuseMap bodies || uniqs.toList.any (fun p => p.2.1.any id || p.2.2) then
    { format := .v3
      bodies := skelMapOfPar workers (fun k _ => funWeight F k) F.ctors bodies
      borrows := keptBorrows borrows
      uniqs := keptUniqs uniqs }
  else
    proposalWithPar workers bodies borrows

theorem proposalFull_par_eq (workers : Nat) (F : Fir.Program) (bodies : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) :
    proposalFullPar workers F bodies borrows uniqs =
      proposalFull F bodies borrows uniqs := by
  unfold proposalFullPar proposalFull
  split
  · rw [skelMapOf_par_eq]
  · exact proposalWith_par_eq workers bodies borrows

/-! ### Parallel `bodyMap?` and decoders -/

private structure ZipNode where
  fuel : Nat
  sk? : Option Skel
  fd? : Option Fir.Fun
  deriving Inhabited

private def collectBodyZipAux :
    Nat → SkelMap → Src.NatMap Fir.Fun → Array ZipNode → Array ZipNode
  | 0, _, _, acc => acc
  | _ + 1, .leaf, .leaf, acc => acc
  | fuel + 1, .node val z o, .node fd zs os, acc =>
    let acc1 := acc.push { fuel, sk? := val, fd? := fd }
    let acc2 := collectBodyZipAux fuel z zs acc1
    collectBodyZipAux fuel o os acc2
  | _ + 1, _, _, acc => acc

private theorem collectBodyZipAux_extends :
    ∀ (fuel : Nat) (m : SkelMap) (source : Src.NatMap Fir.Fun) (acc : Array ZipNode),
      Par.ArrayExtends acc (collectBodyZipAux fuel m source acc)
  | 0, _, _, acc => Par.arrayExtends_refl acc
  | _ + 1, .leaf, .leaf, acc => Par.arrayExtends_refl acc
  | fuel + 1, .node val z o, .node fd zs os, acc => by
    simp only [collectBodyZipAux]
    exact Par.arrayExtends_trans (Par.arrayExtends_push acc _)
      (Par.arrayExtends_trans (collectBodyZipAux_extends fuel z zs _)
        (collectBodyZipAux_extends fuel o os _))
  | _ + 1, .leaf, .node .., acc => Par.arrayExtends_refl acc
  | _ + 1, .node .., .leaf, acc => Par.arrayExtends_refl acc

private def rebuildBodyZipAux (ctors : List Lam.CtorInfo)
    (res : Array (Except String (Option Code))) :
    Nat → SkelMap → Src.NatMap Fir.Fun → Nat → Except String (Src.NatMap Code × Nat)
  | 0, _, _, _ => throw "own.cert.depth: function-map decoding depth exhausted"
  | _ + 1, .leaf, .leaf, pos => return (.leaf, pos)
  | fuel + 1, .node val z o, .node fd zs os, pos => do
    let body ← match res[pos]? with
      | some r => r
      | none => optional? ctors fuel val (fd.map (·.body))
    let (z', p1) ← rebuildBodyZipAux ctors res fuel z zs (pos + 1)
    let (o', p2) ← rebuildBodyZipAux ctors res fuel o os p1
    return (.node body z' o', p2)
  | _ + 1, _, _, _ =>
    throw "own.cert.functions: complete source and candidate map shapes differ"

private theorem rebuildBodyZipAux_eq (ctors : List Lam.CtorInfo)
    (full : Array ZipNode) (res : Array (Except String (Option Code)))
    (hres : ∀ (i : Nat) (zn : ZipNode), full[i]? = some zn →
      res[i]? = some (optional? ctors zn.fuel zn.sk? (zn.fd?.map Fir.Fun.body))) :
    ∀ (fuel : Nat) (m : SkelMap) (source : Src.NatMap Fir.Fun) (acc : Array ZipNode),
      Par.ArrayExtends (collectBodyZipAux fuel m source acc) full →
      rebuildBodyZipAux ctors res fuel m source acc.size =
        (bodyMap? ctors fuel m source).map (·, (collectBodyZipAux fuel m source acc).size)
  | 0, _, _, _, _ => rfl
  | _ + 1, .leaf, .leaf, _, _ => rfl
  | _ + 1, .leaf, .node .., _, _ => rfl
  | _ + 1, .node .., .leaf, _, _ => rfl
  | fuel + 1, .node val z o, .node fd zs os, acc, hext => by
    simp only [collectBodyZipAux] at hext ⊢
    let zn : ZipNode := { fuel, sk? := val, fd? := fd }
    let acc1 := acc.push zn
    have h1z := collectBodyZipAux_extends fuel z zs acc1
    have hzo := collectBodyZipAux_extends fuel o os (collectBodyZipAux fuel z zs acc1)
    have h1full := Par.arrayExtends_trans h1z (Par.arrayExtends_trans hzo hext)
    have hposLt : acc.size < acc1.size := by simp [acc1]
    have hfullAt : full[acc.size]? = some zn := by
      rw [h1full.2 acc.size hposLt]
      exact Par.getElem?_push_size acc zn
    have hresAt : res[acc.size]? = some (optional? ctors fuel val (fd.map (·.body))) :=
      hres acc.size zn hfullAt
    have hz := rebuildBodyZipAux_eq ctors full res hres fuel z zs acc1
      (Par.arrayExtends_trans hzo hext)
    have ho := rebuildBodyZipAux_eq ctors full res hres fuel o os
      (collectBodyZipAux fuel z zs acc1) hext
    have hsz1 : acc1.size = acc.size + 1 := by simp [acc1]
    rw [hsz1] at hz
    unfold rebuildBodyZipAux bodyMap?
    simp only [hresAt, bind, Except.bind, pure, Except.pure]
    cases optional? ctors fuel val (fd.map (·.body)) with
    | error e => rfl
    | ok body =>
      dsimp only
      rw [hz]
      cases bodyMap? ctors fuel z zs with
      | error e => rfl
      | ok z' =>
        dsimp only [Except.map]
        rw [ho]
        cases bodyMap? ctors fuel o os with
        | error e => rfl
        | ok o' => rfl

/-- Deterministic `workers`-way parallel `bodyMap?` preserving exact error-first order. -/
def bodyMapPar? (workers : Nat) (ctors : List Lam.CtorInfo := []) (fuel : Nat)
    (m : SkelMap) (source : Src.NatMap Fir.Fun) : Except String (Src.NatMap Code) :=
  if workers ≤ 1 then bodyMap? ctors fuel m source
  else
    let work := collectBodyZipAux fuel m source #[]
    if work.size ≤ 1 then bodyMap? ctors fuel m source
    else
      let results := Par.parMapRangeWeighted workers
        (fun i => match work[i]? with
          | some zn => (zn.fd?.map (·.vars)).getD 1
          | none => 0)
        work.size
        (fun i => match work[i]? with
          | some zn => optional? ctors zn.fuel zn.sk? (zn.fd?.map (·.body))
          | none => .ok none)
      (rebuildBodyZipAux ctors results fuel m source 0).map Prod.fst

theorem bodyMap_par_eq (workers : Nat) (ctors : List Lam.CtorInfo) (fuel : Nat)
    (m : SkelMap) (source : Src.NatMap Fir.Fun) :
    bodyMapPar? workers ctors fuel m source = bodyMap? ctors fuel m source := by
  unfold bodyMapPar?
  split
  · rfl
  · dsimp only
    split
    · rfl
    · let work := collectBodyZipAux fuel m source #[]
      rw [Par.parMapRangeWeighted_eq]
      let results := (List.range work.size).toArray.map fun i =>
        match work[i]? with
        | some zn => optional? ctors zn.fuel zn.sk? (zn.fd?.map Fir.Fun.body)
        | none => .ok none
      have hres : ∀ (i : Nat) (zn : ZipNode), work[i]? = some zn →
          results[i]? = some (optional? ctors zn.fuel zn.sk? (zn.fd?.map Fir.Fun.body)) := by
        intro i zn hi
        have hlt : i < work.size := (Array.getElem?_eq_some_iff.mp hi).1
        have hidx : results[i]? = some (match work[i]? with
            | some zn => optional? ctors zn.fuel zn.sk? (zn.fd?.map Fir.Fun.body)
            | none => .ok none) := by
          simp [results, hlt]
        rw [hidx, hi]
      have hrb := rebuildBodyZipAux_eq ctors work results hres fuel m source #[]
        (Par.arrayExtends_refl work)
      change (rebuildBodyZipAux ctors results fuel m source (#[] : Array ZipNode).size).map Prod.fst =
        bodyMap? ctors fuel m source
      rw [hrb]
      cases bodyMap? ctors fuel m source <;> rfl

/-- Deterministic `workers`-way parallel `decodeNatCells`. -/
def decodeNatCellsPar (workers : Nat) (F : Fir.Program) (p : Proposal) :
    Except String (Src.NatMap Code × BorrowSigs × UniqSigs) :=
  match p.format with
  | .natCells => return (← bodyMapPar? workers F.ctors maxDepth p.bodies F.funs, p.borrows, p.uniqs)
  | _ => throw "own.cert.version: not the big-Nat mode's wire format"

theorem decodeNatCells_par_eq (workers : Nat) (F : Fir.Program) (p : Proposal) :
    decodeNatCellsPar workers F p = decodeNatCells F p := by
  unfold decodeNatCellsPar decodeNatCells
  cases p.format <;> simp only [bodyMap_par_eq]

/-- Deterministic `workers`-way parallel `decodeFull`. -/
def decodeFullPar (workers : Nat) (F : Fir.Program) (p : Proposal) :
    Except String (Src.NatMap Code × BorrowSigs × UniqSigs) :=
  match p.format with
  | .v1 => return (← bodyMapPar? workers F.ctors maxDepth p.bodies F.funs, .leaf, .leaf)
  | .v2 => return (← bodyMapPar? workers F.ctors maxDepth p.bodies F.funs, p.borrows, .leaf)
  | .v3 => return (← bodyMapPar? workers F.ctors maxDepth p.bodies F.funs, p.borrows, p.uniqs)
  | .natCells => throw "own.cert.version: unsupported wire format"

theorem decodeFull_par_eq (workers : Nat) (F : Fir.Program) (p : Proposal) :
    decodeFullPar workers F p = decodeFull F p := by
  unfold decodeFullPar decodeFull
  cases p.format <;> simp only [bodyMap_par_eq]

/-! ### Parallel `paramTotal`, `capturedWork`, `sourceNodes` -/

mutual
private theorem capturedCode_add (Δ : Src.NatMap Nat) :
    ∀ (acc : Nat) (c : Code), capturedCode Δ acc c = acc + capturedCode Δ 0 c
  | acc, .act _ k | acc, .bind _ _ k | acc, .reset _ _ _ _ _ k
  | acc, .reuse _ _ _ _ _ k | acc, .dropSlot _ k | acc, .ensureUnique _ _ k => by
    simp only [capturedCode]
    exact capturedCode_add Δ acc k
  | acc, .jp j _ captured rec body k => by
    simp only [capturedCode]
    rw [capturedCode_add _ (acc + captured.length) body,
        capturedCode_add _ (0 + captured.length) body,
        capturedCode_add _ (acc + captured.length + _) k,
        capturedCode_add _ (0 + captured.length + _) k]
    omega
  | acc, .jmp j _ => by simp [capturedCode]
  | acc, .case _ alts dflt => by
    simp only [capturedCode]
    rw [capturedAlts_add Δ acc alts, capturedAlts_add Δ 0 alts,
        capturedOpt_add Δ (acc + _) dflt, capturedOpt_add Δ (0 + _) dflt]
    omega
  | acc, .ret _ | acc, .tcall .. | acc, .trap => by simp [capturedCode]

private theorem capturedAlts_add (Δ : Src.NatMap Nat) :
    ∀ (acc : Nat) (alts : List Alt), capturedAlts Δ acc alts = acc + capturedAlts Δ 0 alts
  | acc, [] => by simp [capturedAlts]
  | acc, .mk _ body :: rest => by
    simp only [capturedAlts]
    rw [capturedCode_add Δ acc body, capturedCode_add Δ 0 body,
        capturedAlts_add Δ (acc + _) rest, capturedAlts_add Δ (0 + _) rest]
    omega

private theorem capturedOpt_add (Δ : Src.NatMap Nat) :
    ∀ (acc : Nat) (dflt : Option Code), capturedOpt Δ acc dflt = acc + capturedOpt Δ 0 dflt
  | acc, none => by simp [capturedOpt]
  | acc, some c => by simp only [capturedOpt]; exact capturedCode_add Δ acc c
end

mutual
private theorem joinParamsCode_add :
    ∀ (acc : Nat) (c : Fir.Code), joinParamsCode acc c = acc + joinParamsCode 0 c
  | acc, .bind _ _ k => by simp only [joinParamsCode]; exact joinParamsCode_add acc k
  | acc, .jp _ ps _ b k => by
    simp only [joinParamsCode]
    rw [joinParamsCode_add (acc + ps.length) b, joinParamsCode_add (0 + ps.length) b,
        joinParamsCode_add (acc + ps.length + _) k, joinParamsCode_add (0 + ps.length + _) k]
    omega
  | acc, .jmp .. | acc, .ret _ | acc, .tcall .. | acc, .trap => by simp [joinParamsCode]
  | acc, .case _ alts dflt => by
    simp only [joinParamsCode]
    rw [joinParamsAlts_add acc alts, joinParamsAlts_add 0 alts,
        joinParamsOpt_add (acc + _) dflt, joinParamsOpt_add (0 + _) dflt]
    omega

private theorem joinParamsAlts_add :
    ∀ (acc : Nat) (alts : List Fir.Alt), joinParamsAlts acc alts = acc + joinParamsAlts 0 alts
  | acc, [] => by simp [joinParamsAlts]
  | acc, .mk _ body :: rest => by
    simp only [joinParamsAlts]
    rw [joinParamsCode_add acc body, joinParamsCode_add 0 body,
        joinParamsAlts_add (acc + _) rest, joinParamsAlts_add (0 + _) rest]
    omega

private theorem joinParamsOpt_add :
    ∀ (acc : Nat) (dflt : Option Fir.Code), joinParamsOpt acc dflt = acc + joinParamsOpt 0 dflt
  | acc, none => by simp [joinParamsOpt]
  | acc, some c => by simp only [joinParamsOpt]; exact joinParamsCode_add acc c
end

/-- Deterministic `workers`-way parallel `paramTotal`. -/
def paramTotalPar (workers : Nat) (F : Fir.Program) : Nat :=
  Par.parSumRange workers (funWeight F) F.size fun f =>
    match F.fun? f with
    | none => 0
    | some fd => fd.params.length + joinParamsCode 0 fd.body

theorem paramTotal_par_eq (workers : Nat) (F : Fir.Program) :
    paramTotalPar workers F = paramTotal F := by
  unfold paramTotalPar paramTotal
  rw [Par.parSumRange_eq]
  have hfn : (fun acc f => acc + match F.fun? f with
        | none => 0
        | some fd => fd.params.length + joinParamsCode 0 fd.body) =
      (fun acc f => match F.fun? f with
        | none => acc
        | some fd => joinParamsCode (acc + fd.params.length) fd.body) := by
    funext acc f
    cases F.fun? f with
    | none => simp
    | some fd =>
      dsimp only
      rw [joinParamsCode_add (acc + fd.params.length) fd.body]
      exact (Nat.add_assoc acc fd.params.length (joinParamsCode 0 fd.body)).symm
  rw [hfn]

/-- Deterministic `workers`-way parallel `checkParamTotal`. -/
def checkParamTotalPar (workers limit : Nat) (F : Fir.Program) : Except String Unit :=
  let total := paramTotalPar workers F
  if total ≤ limit then .ok ()
  else .error s!"own.cert.params: the program has {total} parameters (of its functions and join points together), past the limit {limit} (Anf.maxParamTotal)"

theorem checkParamTotal_par_eq (workers limit : Nat) (F : Fir.Program) :
    checkParamTotalPar workers limit F = checkParamTotal limit F := by
  unfold checkParamTotalPar checkParamTotal
  rw [paramTotal_par_eq]

private theorem foldl_range_getElem?_eq {α : Type} (xs : Array α) (f : α → Nat) (g : Nat → Nat)
    (hg : ∀ i, g i = match xs[i]? with | some x => f x | none => 0) :
    (List.range xs.size).foldl (fun acc i => acc + g i) 0 =
      xs.toList.foldl (fun acc x => acc + f x) 0 := by
  have hsub : ∀ (l : List α) (base : Nat),
      (List.range l.length).foldl (fun acc i => acc + match l[i]? with | some x => f x | none => 0) base =
        l.foldl (fun acc x => acc + f x) base := by
    intro l
    induction l with
    | nil => intro base; rfl
    | cons a rest ih =>
      intro base
      rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
      exact ih (base + f a)
  have hlen : xs.size = xs.toList.length := by simp
  have hcongr : (List.range xs.size).foldl (fun acc i => acc + g i) 0 =
      (List.range xs.toList.length).foldl
      (fun acc i => acc + match xs.toList[i]? with | some x => f x | none => 0) 0 := by
    rw [hlen]
    congr 1
    funext acc i
    rw [hg i, ← Array.getElem?_toList]
  rw [hcongr]
  exact hsub xs.toList 0

/-- Deterministic `workers`-way parallel `capturedWork`. -/
def capturedWorkPar (workers : Nat) (F : Fir.Program) (bodies : Src.NatMap Code) : Nat :=
  let entries := bodies.toList.toArray
  Par.parSumRange workers
    (fun i => match entries[i]? with | some p => funWeight F p.1 | none => 0)
    entries.size
    (fun i => match entries[i]? with | some p => capturedCode .leaf 0 p.2 | none => 0)

theorem capturedWork_par_eq (workers : Nat) (F : Fir.Program) (bodies : Src.NatMap Code) :
    capturedWorkPar workers F bodies = capturedWork bodies := by
  unfold capturedWorkPar capturedWork
  dsimp only
  rw [Par.parSumRange_eq]
  rw [foldl_range_getElem?_eq (bodies.toList.toArray) (fun p => capturedCode .leaf 0 p.2)
    (fun i => match bodies.toList.toArray[i]? with | some p => capturedCode .leaf 0 p.2 | none => 0)
    (fun i => by cases bodies.toList.toArray[i]? <;> rfl)]
  have hfn : (fun acc (p : Nat × Code) => acc + capturedCode .leaf 0 p.2) =
      (fun acc (_, body) => capturedCode .leaf acc body) := by
    funext acc p
    exact (capturedCode_add .leaf acc p.2).symm
  rw [hfn]

/-- Deterministic `workers`-way parallel `checkBudget`. -/
def checkBudgetPar (workers budget : Nat) (F : Fir.Program) (bodies : Src.NatMap Code) :
    Except String Unit :=
  let work := capturedWorkPar workers F bodies
  if work ≤ budget then .ok ()
  else .error s!"own.cert.budget: the ownership certificate makes the checker take {work} captured tokens (jumps and join declarations), past the limit {budget} (capturedBudget)"

theorem checkBudget_par_eq (workers budget : Nat) (F : Fir.Program) (bodies : Src.NatMap Code) :
    checkBudgetPar workers budget F bodies = checkBudget budget bodies := by
  unfold checkBudgetPar checkBudget
  rw [capturedWork_par_eq]

/-- Deterministic `workers`-way parallel `sourceNodes`. -/
def sourceNodesPar (workers : Nat) (F : Fir.Program) : Nat :=
  let entries := F.funs.toList.toArray
  Par.parSumRange workers
    (fun i => match entries[i]? with | some p => p.2.vars + 1 | none => 0)
    entries.size
    (fun i => match entries[i]? with | some p => p.2.body.size | none => 0)

theorem sourceNodes_par_eq (workers : Nat) (F : Fir.Program) :
    sourceNodesPar workers F = sourceNodes F := by
  unfold sourceNodesPar sourceNodes
  dsimp only
  rw [Par.parSumRange_eq]
  rw [foldl_range_getElem?_eq (F.funs.toList.toArray) (fun p => p.2.body.size)
    (fun i => match F.funs.toList.toArray[i]? with | some p => p.2.body.size | none => 0)
    (fun i => by cases F.funs.toList.toArray[i]? <;> rfl)]

/-- Deterministic `workers`-way parallel `capturedBudget`. -/
def capturedBudgetPar (workers : Nat) (F : Fir.Program) : Nat :=
  Anf.maxCapturedWork + Anf.capturedWorkPerNode * sourceNodesPar workers F

theorem capturedBudget_par_eq (workers : Nat) (F : Fir.Program) :
    capturedBudgetPar workers F = capturedBudget F := by
  unfold capturedBudgetPar capturedBudget
  rw [sourceNodes_par_eq]

/-! ### Parallel `inferJUniqMap`, `checkMapEJ`, `ownSigs`, `checkOwnedAuto`, `admitNatCellsPar` -/

private theorem foldl_congr_mem_cert {α β : Type} {l : List α} {f g : β → α → β} (init : β)
    (h : ∀ acc x, x ∈ l → f acc x = g acc x) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [h init a (List.mem_cons_self ..)]
    exact ih _ fun acc x hx => h acc x (List.mem_cons_of_mem _ hx)

private def inferJUniqAt (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (natCells : Bool) (f : Fir.FunId) : Option JUniq :=
  match F.fun? f, candidate.get? f with
  | some fd, some body =>
    let Γ0 := Ctx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
      (uniqs.getD f ([], false)).1
    let ju := inferJUniq Γ0 body borrows uniqs F.ctors F.known natCells
    match ju with
    | .leaf => none
    | _ => some ju
  | _, _ => none

/-- Deterministic `workers`-way parallel `inferJUniqMap`. -/
def inferJUniqMapPar (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    Src.NatMap JUniq :=
  let arr : Array (Option JUniq) :=
    Par.parMapRangeWeighted workers (funWeight F) F.size
      (inferJUniqAt F candidate borrows uniqs natCells)
  (List.range F.size).foldl (init := .leaf) fun acc f =>
    match arr[f]? with
    | some (some ju) => acc.insert f ju
    | _ => acc

theorem inferJUniqMap_par_eq (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (natCells : Bool) :
    inferJUniqMapPar workers F candidate borrows uniqs natCells =
      inferJUniqMap F candidate borrows uniqs natCells := by
  unfold inferJUniqMapPar inferJUniqMap
  dsimp only
  rw [Par.parMapRangeWeighted_eq]
  apply foldl_congr_mem_cert
  intro acc f hf
  have hlt : f < F.size := List.mem_range.mp hf
  have hget : ((List.range F.size).toArray.map (inferJUniqAt F candidate borrows uniqs natCells))[f]? =
      some (inferJUniqAt F candidate borrows uniqs natCells f) := by simp [hlt]
  rw [hget]
  unfold inferJUniqAt
  cases F.fun? f with
  | none => rfl
  | some fd =>
    cases candidate.get? f with
    | none => rfl
    | some body =>
      dsimp only
      cases inferJUniq (Ctx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
          (uniqs.getD f ([], false)).1) body borrows uniqs F.ctors F.known natCells <;> rfl

/-- Single-function check helper for `checkMapEJPar`. -/
def checkFunJAt (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (allowUniqReset natCells : Bool)
    (sigs : OwnSigs) (f : Fir.FunId) : Except String Unit :=
  match F.fun? f, candidate.get? f with
  | some fd, some body =>
    match checkBodyEJ fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
        F.ctors F.known allowUniqReset natCells sigs.duns (sigs.duns.getD f ([], false))
        (sigs.jUniqs.getD f .leaf) (sigs.jDuns.getD f .leaf) with
    | .ok () => .ok ()
    | .error e => .error s!"f{f}: {e}"
  | _, _ => .error s!"f{f}: missing"

private theorem firstError_checkFunJAt (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (allowUniqReset natCells : Bool) (sigs : OwnSigs) :
    ∀ (fs : List Fir.FunId),
      Par.firstError (fs.map (checkFunJAt F candidate borrows uniqs allowUniqReset natCells sigs)) =
        checkFunsJ F candidate fs borrows uniqs allowUniqReset natCells sigs
  | [] => rfl
  | f :: fs => by
    simp only [List.map_cons, checkFunJAt, checkFunsJ]
    cases F.fun? f with
    | none => rfl
    | some fd =>
      cases candidate.get? f with
      | none => rfl
      | some body =>
        dsimp only
        cases checkBodyEJ fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
            F.ctors F.known allowUniqReset natCells sigs.duns (sigs.duns.getD f ([], false))
            (sigs.jUniqs.getD f .leaf) (sigs.jDuns.getD f .leaf) with
        | error e => rfl
        | ok u => cases u; exact firstError_checkFunJAt F candidate borrows uniqs allowUniqReset natCells sigs fs

/-- Deterministic `workers`-way parallel `checkMapEJ`. -/
def checkMapEJPar (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false)
    (sigs : OwnSigs) : Except String Unit := do
  unless sameShape F.funs candidate do throw "candidate and source function maps differ in shape"
  Par.parExceptRange workers (funWeight F) F.size
    (checkFunJAt F candidate borrows uniqs (!mapHasEnsureUnique candidate) natCells sigs)

theorem checkMapEJ_par_eq (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (natCells : Bool)
    (sigs : OwnSigs) :
    checkMapEJPar workers F candidate borrows uniqs natCells sigs =
      checkMapEJ F candidate borrows uniqs natCells sigs := by
  unfold checkMapEJPar checkMapEJ
  rw [Par.parExceptRange_eq, firstError_checkFunJAt]

/-- Single-function check helper for `checkMapEPar`. -/
def checkFunAt (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (allowUniqReset natCells : Bool)
    (f : Fir.FunId) : Except String Unit :=
  match F.fun? f, candidate.get? f with
  | some fd, some body =>
    match checkBodyE fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
        F.ctors F.known allowUniqReset natCells with
    | .ok () => .ok ()
    | .error e => .error s!"f{f}: {e}"
  | _, _ => .error s!"f{f}: missing"

private theorem firstError_checkFunAt (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (allowUniqReset natCells : Bool) :
    ∀ (fs : List Fir.FunId),
      Par.firstError (fs.map (checkFunAt F candidate borrows uniqs allowUniqReset natCells)) =
        checkFuns F candidate fs borrows uniqs allowUniqReset natCells
  | [] => rfl
  | f :: fs => by
    simp only [List.map_cons, checkFunAt, checkFuns]
    cases F.fun? f with
    | none => rfl
    | some fd =>
      cases candidate.get? f with
      | none => rfl
      | some body =>
        dsimp only
        cases checkBodyE fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
            F.ctors F.known allowUniqReset natCells with
        | error e => rfl
        | ok u => cases u; exact firstError_checkFunAt F candidate borrows uniqs allowUniqReset natCells fs

/-- Deterministic `workers`-way parallel `checkMapE`. -/
def checkMapEPar (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    Except String Unit := do
  unless sameShape F.funs candidate do throw "candidate and source function maps differ in shape"
  Par.parExceptRange workers (funWeight F) F.size
    (checkFunAt F candidate borrows uniqs (!mapHasEnsureUnique candidate) natCells)

theorem checkMapE_par_eq (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (natCells : Bool) :
    checkMapEPar workers F candidate borrows uniqs natCells =
      checkMapE F candidate borrows uniqs natCells := by
  unfold checkMapEPar checkMapE
  rw [Par.parExceptRange_eq, firstError_checkFunAt]

/-- Deterministic `workers`-way parallel `ownSigsC`. -/
def ownSigsCPar (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    OwnSigs :=
  let allowReset := !mapHasEnsureUnique candidate
  let arr : Array (Option JUniq) :=
    Par.parMapRangeWeighted workers (funWeight F) F.size fun f =>
      match F.fun? f, candidate.get? f with
      | some fd, some body =>
        some (effectiveJUniq fd body borrows (borrows.getD f []) uniqs
          (uniqs.getD f ([], false)) F.ctors F.known allowReset natCells)
      | _, _ => none
  { jUniqs := (List.range F.size).foldl (init := .leaf) fun acc f =>
      match arr[f]? with
      | some (some ju) => acc.insert f ju
      | _ => acc }

theorem ownSigsC_par_eq (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (natCells : Bool) :
    ownSigsCPar workers F candidate borrows uniqs natCells =
      ownSigsC F candidate borrows uniqs natCells := by
  unfold ownSigsCPar ownSigsC
  dsimp only
  rw [Par.parMapRangeWeighted_eq]
  congr 1
  apply foldl_congr_mem_cert
  intro acc f hf
  have hlt : f < F.size := List.mem_range.mp hf
  have hget : ((List.range F.size).toArray.map fun (f : Nat) =>
      match F.fun? f, candidate.get? f with
      | some fd, some body =>
        some (effectiveJUniq fd body borrows (borrows.getD f []) uniqs
          (uniqs.getD f ([], false)) F.ctors F.known (!mapHasEnsureUnique candidate) natCells)
      | _, _ => none)[f]? =
      some (match F.fun? f, candidate.get? f with
        | some fd, some body =>
          some (effectiveJUniq fd body borrows (borrows.getD f []) uniqs
            (uniqs.getD f ([], false)) F.ctors F.known (!mapHasEnsureUnique candidate) natCells)
        | _, _ => none) := by
    simp [hlt]
  rw [hget]
  cases F.fun? f <;> cases candidate.get? f <;> rfl

/-- Deterministic `workers`-way parallel `ownSigsA`. -/
def ownSigsAPar (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    OwnSigs :=
  let jUniqs := inferJUniqMapPar workers F candidate borrows uniqs natCells
  let (duns, jDuns) := inferDun F candidate borrows uniqs jUniqs natCells
  { duns, jUniqs, jDuns }

theorem ownSigsA_par_eq (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (natCells : Bool) :
    ownSigsAPar workers F candidate borrows uniqs natCells =
      ownSigsA F candidate borrows uniqs natCells := by
  unfold ownSigsAPar ownSigsA
  rw [inferJUniqMap_par_eq]

/-- Deterministic `workers`-way parallel `sigsAccepted`. -/
def sigsAcceptedPar (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false)
    (sigs : OwnSigs) : Bool :=
  dunsValid F borrows uniqs sigs.duns &&
    (checkMapEJPar workers F candidate borrows uniqs natCells sigs).isOk

theorem sigsAccepted_par_eq (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (natCells : Bool)
    (sigs : OwnSigs) :
    sigsAcceptedPar workers F candidate borrows uniqs natCells sigs =
      sigsAccepted F candidate borrows uniqs natCells sigs := by
  unfold sigsAcceptedPar sigsAccepted
  rw [checkMapEJ_par_eq]

/-- Deterministic `workers`-way parallel `ownSigs`. -/
def ownSigsPar (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    OwnSigs :=
  let sa := ownSigsAPar workers F candidate borrows uniqs natCells
  if sigsAcceptedPar workers F candidate borrows uniqs natCells sa then sa
  else ownSigsCPar workers F candidate borrows uniqs natCells

theorem ownSigs_par_eq (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (natCells : Bool) :
    ownSigsPar workers F candidate borrows uniqs natCells =
      ownSigs F candidate borrows uniqs natCells := by
  unfold ownSigsPar ownSigs
  simp only [ownSigsA_par_eq, sigsAccepted_par_eq, ownSigsC_par_eq]

/-- Deterministic `workers`-way parallel `checkOwnedAuto`, avoiding redundant `checkMapEJ`
re-verification when `ownSigsA` already passed `sigsAcceptedPar`. -/
def checkOwnedAutoPar (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) : Bool :=
  if programDomainPar workers F && checkBoolPins F && borrowsValid F borrows &&
      uniqsValid F borrows uniqs then
    let sa := ownSigsAPar workers F candidate borrows uniqs natCells
    if sigsAcceptedPar workers F candidate borrows uniqs natCells sa then true
    else
      let sc := ownSigsCPar workers F candidate borrows uniqs natCells
      sigsAcceptedPar workers F candidate borrows uniqs natCells sc
  else false

theorem checkOwnedAuto_par_eq (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (natCells : Bool) :
    checkOwnedAutoPar workers F candidate borrows uniqs natCells =
      checkOwnedAuto F candidate borrows uniqs natCells := by
  unfold checkOwnedAutoPar checkOwnedAuto checkOwnedJ ownSigs
  simp only [programDomain_par_eq, ownSigsA_par_eq, sigsAccepted_par_eq, ownSigsC_par_eq]
  cases hpre : (programDomain F && checkBoolPins F && borrowsValid F borrows && uniqsValid F borrows uniqs) with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    cases hsa : sigsAccepted F candidate borrows uniqs natCells
        (ownSigsA F candidate borrows uniqs natCells) with
    | true =>
      simp only [↓reduceIte]
      unfold sigsAccepted at hsa
      exact hsa.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rfl

/-- Deterministic `workers`-way parallel `checkContractOwnedAuto`. -/
def checkContractOwnedAutoPar (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) : Bool :=
  if contractProgramDomainPar workers F && checkBoolPins F && borrowsValid F borrows &&
      uniqsValid F borrows uniqs then
    let sa := ownSigsAPar workers F candidate borrows uniqs natCells
    if sigsAcceptedPar workers F candidate borrows uniqs natCells sa then true
    else
      let sc := ownSigsCPar workers F candidate borrows uniqs natCells
      sigsAcceptedPar workers F candidate borrows uniqs natCells sc
  else false

theorem checkContractOwnedAuto_par_eq (workers : Nat) (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (natCells : Bool) :
    checkContractOwnedAutoPar workers F candidate borrows uniqs natCells =
      checkContractOwnedAuto F candidate borrows uniqs natCells := by
  unfold checkContractOwnedAutoPar checkContractOwnedAuto checkContractOwnedJ ownSigs
  simp only [contractProgramDomain_par_eq, ownSigsA_par_eq, sigsAccepted_par_eq, ownSigsC_par_eq]
  cases hpre : (contractProgramDomain F && checkBoolPins F && borrowsValid F borrows && uniqsValid F borrows uniqs) with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    cases hsa : sigsAccepted F candidate borrows uniqs natCells
        (ownSigsA F candidate borrows uniqs natCells) with
    | true =>
      simp only [↓reduceIte]
      unfold sigsAccepted at hsa
      exact hsa.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rfl

/-- Deterministic `workers`-way parallel `admitNatCells`: parallelizes `checkParamTotal`,
`decodeNatCells` (`bodyMap?`), `checkBudget` (`capturedWork`), `programDomain`, `inferJUniqMap`,
`checkMapEJ`, `ownSigsC`, and refusal `checkMapE`, with kernel-proved equality to `admitNatCells`. -/
def admitNatCellsPar (workers : Nat) (F : Fir.Program) (p : Proposal)
    (budget : Nat := capturedBudgetPar workers F) (params : Nat := Anf.maxParamTotal) :
    Except String Program := do
  checkParamTotalPar workers params F
  let (bodies, borrows, uniqs) ← decodeNatCellsPar workers F p
  checkBudgetPar workers budget F bodies
  if checkOwnedAutoPar workers F bodies borrows uniqs true then
    return { source := F, bodies, borrows, uniqs }
  else
    match checkMapEPar workers F bodies borrows uniqs true with
    | .error e => throw s!"own.cert.check: big-Nat ownership proposal refused: {e}"
    | .ok () => throw "own.cert.check: big-Nat ownership proposal or source domain refused"

theorem admitNatCells_par_eq (workers : Nat) (F : Fir.Program) (p : Proposal)
    (budget : Nat := capturedBudget F) (params : Nat := Anf.maxParamTotal) :
    admitNatCellsPar workers F p budget params = admitNatCells F p budget params := by
  unfold admitNatCellsPar admitNatCells
  simp only [checkParamTotal_par_eq, decodeNatCells_par_eq, checkBudget_par_eq,
    checkOwnedAuto_par_eq, checkMapE_par_eq]

/-- Deterministic `workers`-way parallel `admit`. -/
def admitPar (workers : Nat) (F : Fir.Program) (p : Proposal)
    (budget : Nat := capturedBudgetPar workers F) (params : Nat := Anf.maxParamTotal) :
    Except String Program := do
  checkParamTotalPar workers params F
  let (bodies, borrows, uniqs) ← decodeFullPar workers F p
  checkBudgetPar workers budget F bodies
  if checkOwnedAutoPar workers F bodies borrows uniqs then
    return { source := F, bodies, borrows, uniqs }
  else throw (checkRefusal (programDomainPar workers F) F bodies borrows uniqs)

theorem admit_par_eq (workers : Nat) (F : Fir.Program) (p : Proposal)
    (budget : Nat := capturedBudget F) (params : Nat := Anf.maxParamTotal) :
    admitPar workers F p budget params = admit F p budget params := by
  unfold admitPar admit
  simp only [checkParamTotal_par_eq, decodeFull_par_eq, checkBudget_par_eq,
    checkOwnedAuto_par_eq, programDomain_par_eq]

/-- Deterministic `workers`-way parallel `admitContract`. -/
def admitContractPar (workers : Nat) (F : Fir.Program) (p : Proposal)
    (budget : Nat := capturedBudgetPar workers F) (params : Nat := Anf.maxParamTotal) :
    Except String Program := do
  checkParamTotalPar workers params F
  let (bodies, borrows, uniqs) ← decodeFullPar workers F p
  checkBudgetPar workers budget F bodies
  if checkContractOwnedAutoPar workers F bodies borrows uniqs then
    return { source := F, bodies, borrows, uniqs }
  else throw (checkRefusal (contractProgramDomainPar workers F) F bodies borrows uniqs)

theorem admitContract_par_eq (workers : Nat) (F : Fir.Program) (p : Proposal)
    (budget : Nat := capturedBudget F) (params : Nat := Anf.maxParamTotal) :
    admitContractPar workers F p budget params = admitContract F p budget params := by
  unfold admitContractPar admitContract
  simp only [checkParamTotal_par_eq, decodeFull_par_eq, checkBudget_par_eq,
    checkContractOwnedAuto_par_eq, contractProgramDomain_par_eq]

end IxCC.Own.Plain.Certificate
