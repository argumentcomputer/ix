import IxCC.Own.Plain.Check
import IxCC.Own.Plain.Owned
import IxCC.Own.Plain.Auto
import IxCC.Recheck.Json
import IxCC.Src.Hints
import IxCC.Anf.Budget

set_option autoImplicit false
namespace IxCC.Own.Plain.Certificate
open Lean (Json toJson)
open IxCC.Recheck.CertJson (arr nat str nats getArr)

def format : String := "ixcc/own-plain/1"
def formatV2 : String := "ixcc/own-plain/2"
def formatV3 : String := "ixcc/own-plain/3"
def maxDepth : Nat := 4096

/-- **The big-`Nat` mode's envelope** (`natCells`): v3's layout `[tag, bodies, borrows, uniqs]` under its
own tag, written only for a program compiled in the mode, whose map the checker judges with
`checkOwned … (natCells := true)`. A default-mode certificate keeps the three tags above, byte for byte.
The tag is the only place a verifier learns the mode, and only admission reads it. Until the
machine-level theorem at `true` exists no verifier admits it: `decodeFull` refuses the `natCells`
format, so `admit` and `admitContract` refuse it (`admit_natCells`, `admitContract_natCells`), and with
them every replay of a plain-RC certificate (`Recheck.RcReplay.runUnified_natCells` and its siblings).
`encodeNatCells` writes it and the mode's own admission `admitNatCells` reads it; no verifier
calls `admitNatCells`. -/
def formatNatCells : String := "ixcc/own-plain/nat-cells/1"

def action : Action → Json
  | .inc x n => arr [str "inc", nat x, nat n]
  | .dec x => arr [str "dec", nat x]

def action? (j : Json) : Except String Action := do
  match ← getArr j with
  | [.str "inc", x, n] => return .inc (← x.getNat?) (← n.getNat?)
  | [.str "dec", x] => return .dec (← x.getNat?)
  | _ => throw "own.cert.action: expected inc(x,n) or dec(x)"

def ctorIndexOf (ctors : List Lam.CtorInfo) (key : Key.CtorKey) : Nat :=
  ((ctors.zipIdx.find? fun p => p.1.key == key).map (·.2)).getD 0

def optVar : Option Fir.Var → Json
  | none => .null
  | some v => nat v

def optVar? : Json → Except String (Option Fir.Var)
  | .null => pure none
  | j => return some (← j.getNat?)

mutual
def codeWith (ctors : List Lam.CtorInfo) : Code → Json
  | .act a k => arr [str "act", action a, codeWith ctors k]
  | .bind _ _ k => arr [str "bind", codeWith ctors k]
  | .reset s x ctor fields uniq k =>
    arr [str "reset", nat s, nat x, nat (ctorIndexOf ctors ctor.key),
      arr (fields.map optVar), nat (if uniq then 1 else 0), codeWith ctors k]
  | .reuse _ s _ _ uniq k =>
    arr [str "reuse", nat s, nat (if uniq then 1 else 0), codeWith ctors k]
  | .dropSlot s k => arr [str "dropSlot", nat s, codeWith ctors k]
  | .ensureUnique _ _ k => arr [str "ensureUnique", codeWith ctors k]
  | .jp _ _ captured _ b k => arr [str "join", toJson captured, codeWith ctors b, codeWith ctors k]
  | .jmp .. => arr [str "jump"]
  | .case _ alts dflt => arr [str "case", arr (alternativesWith ctors alts), optionalWith ctors dflt]
  | .ret .. => arr [str "return"]
  | .tcall .. => arr [str "tail"]
  | .trap => arr [str "trap"]
def alternativesWith (ctors : List Lam.CtorInfo) : List Alt → List Json
  | [] => []
  | .mk _ b :: bs => codeWith ctors b :: alternativesWith ctors bs
def optionalWith (ctors : List Lam.CtorInfo) : Option Code → Json
  | none => .null
  | some c => codeWith ctors c
end

def code : Code → Json := codeWith []
def alternatives : List Alt → List Json := alternativesWith []
def optional : Option Code → Json := optionalWith []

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

/-! ## Token-stream encoding

A body is written as one flat JSON array of tokens in prefix order (`["stream", tokens]`), so the
certificate text nests at a constant depth whatever the nesting of the code. Straight-line steps
are `"bind"`, `"ensureUnique"`, `["act", a]`, `["reset", …]`, `["reuse", s, u]` and
`["dropSlot", s]`; control tokens are `["case", n, d]` (followed by the streams of the `n`
alternatives and, when `d` is `1`, of the default), `["join", captured]` (followed by the join
body's stream and the continuation's), and the leaves `"jump"`, `"return"`, `"tail"`, `"trap"`.
The counts make the stream readable without the program (`streamSkel?`). -/

mutual
def codeStreamAcc (ctors : List Lam.CtorInfo) : Code → Array Json → Array Json
  | .act a k, acc => codeStreamAcc ctors k (acc.push (arr [str "act", action a]))
  | .bind _ _ k, acc => codeStreamAcc ctors k (acc.push (str "bind"))
  | .reset s x ctor fields uniq k, acc =>
    codeStreamAcc ctors k (acc.push (arr [str "reset", nat s, nat x,
      nat (ctorIndexOf ctors ctor.key), arr (fields.map optVar), nat (if uniq then 1 else 0)]))
  | .reuse _ s _ _ uniq k, acc =>
    codeStreamAcc ctors k (acc.push (arr [str "reuse", nat s, nat (if uniq then 1 else 0)]))
  | .dropSlot s k, acc => codeStreamAcc ctors k (acc.push (arr [str "dropSlot", nat s]))
  | .ensureUnique _ _ k, acc => codeStreamAcc ctors k (acc.push (str "ensureUnique"))
  | .jp _ _ captured _ b k, acc =>
    codeStreamAcc ctors k (codeStreamAcc ctors b (acc.push (arr [str "join", toJson captured])))
  | .jmp .., acc => acc.push (str "jump")
  | .case _ alts dflt, acc =>
    let tok := arr [str "case", nat alts.length, nat (if dflt.isSome then 1 else 0)]
    optStreamAcc ctors dflt (altsStreamAcc ctors alts (acc.push tok))
  | .ret .., acc => acc.push (str "return")
  | .tcall .., acc => acc.push (str "tail")
  | .trap, acc => acc.push (str "trap")

def altsStreamAcc (ctors : List Lam.CtorInfo) : List Alt → Array Json → Array Json
  | [], acc => acc
  | .mk _ b :: bs, acc => altsStreamAcc ctors bs (codeStreamAcc ctors b acc)

def optStreamAcc (ctors : List Lam.CtorInfo) : Option Code → Array Json → Array Json
  | none, acc => acc
  | some c, acc => codeStreamAcc ctors c acc
end

/-- The `["stream", tokens]` form of one body. -/
def streamBody (ctors : List Lam.CtorInfo) (c : Code) : Json :=
  arr [str "stream", Json.arr (codeStreamAcc ctors c #[])]

def bodyMapStreamWith (ctors : List Lam.CtorInfo) : Src.NatMap Code → Json
  | .leaf => arr [str "leaf"]
  | .node value zero one =>
    arr [str "node", (match value with | none => .null | some c => streamBody ctors c),
      bodyMapStreamWith ctors zero, bodyMapStreamWith ctors one]

def bodyMapWith (ctors : List Lam.CtorInfo) : Src.NatMap Code → Json
  | .leaf => arr [str "leaf"]
  | .node value zero one =>
    arr [str "node", optionalWith ctors value, bodyMapWith ctors zero, bodyMapWith ctors one]

mutual
/-- Fast depth-cutoff check: whether nested JSON encoding of `c` exceeds `b` levels.
Stops immediately once `b` reaches `0` (O(b) stack, strictly structural on `Code`). -/
def codeExceedsDepth (b : Nat) : Code → Bool
  | c =>
    match b with
    | 0 => true
    | b' + 1 =>
      match c with
      | .act _ k | .bind _ _ k | .reset _ _ _ _ _ k | .reuse _ _ _ _ _ k | .dropSlot _ k
      | .ensureUnique _ _ k =>
        codeExceedsDepth b' k
      | .jp _ _ _ _ body k => codeExceedsDepth b' body || codeExceedsDepth b' k
      | .case _ alts dflt => altsExceedDepth b' alts || optExceedsDepth b' dflt
      | .jmp .. | .ret .. | .tcall .. | .trap => false

def altsExceedDepth (b : Nat) : List Alt → Bool
  | [] => false
  | .mk _ body :: rest => codeExceedsDepth b body || altsExceedDepth b rest

def optExceedsDepth (b : Nat) : Option Code → Bool
  | none => false
  | some c => codeExceedsDepth b c
end

/-- Whether nested JSON encoding of `m` exceeds `b` levels (strictly structural on `NatMap`). -/
def bodyMapExceedsDepth (b : Nat) : Src.NatMap Code → Bool
  | m =>
    match b with
    | 0 => true
    | b' + 1 =>
      match m with
      | .leaf => false
      | .node v z o =>
        optExceedsDepth b' v || bodyMapExceedsDepth b' z || bodyMapExceedsDepth b' o

/-- Nesting depth above which `bodyMapAutoWith` writes the token-stream form. Only a choice of
form: the stream form nests at a constant depth, so no program is refused by it. -/
def streamEncodeDepthThreshold : Nat := 200

/-- Encode a `Code` body map: the nested form of `bodyMapWith` when it nests within
`streamEncodeDepthThreshold`, the token-stream form (`bodyMapStreamWith`) otherwise. -/
def bodyMapAutoWith (ctors : List Lam.CtorInfo) (m : Src.NatMap Code) : Json :=
  if bodyMapExceedsDepth streamEncodeDepthThreshold m then bodyMapStreamWith ctors m
  else bodyMapWith ctors m

def bodyMap : Src.NatMap Code → Json := bodyMapWith []

def bodyMap? (ctors : List Lam.CtorInfo := []) : Nat → SkelMap → Src.NatMap Fir.Fun → Except String (Src.NatMap Code)
  | 0, _, _ => throw "own.cert.depth: function-map decoding depth exhausted"
  | fuel + 1, m, source =>
    match m, source with
    | .leaf, .leaf => return .leaf
    | .node value zero one, .node fd zs os => do
      let body ← optional? ctors fuel value (fd.map (·.body))
      return .node body (← bodyMap? ctors fuel zero zs) (← bodyMap? ctors fuel one os)
    | _, _ => throw "own.cert.functions: complete source and candidate map shapes differ"

def borrowMask (bs : List Bool) : Json :=
  arr (bs.map fun b => nat (if b then 1 else 0))

def borrowMask? (j : Json) : Except String (List Bool) := do
  (← getArr j).mapM fun x => do
    match ← x.getNat? with
    | 0 => pure false
    | 1 => pure true
    | _ => throw "own.cert.borrows: expected 0 or 1 borrow flag"

def borrowMap (borrows : BorrowSigs) : Json :=
  arr (borrows.toList.filterMap fun (f, bs) =>
    if bs.any id then some (arr [nat f, borrowMask bs]) else none)

def borrowMap? (j : Json) : Except String BorrowSigs := do
  let items ← getArr j
  items.foldlM (fun m item => do
    match ← getArr item with
    | [fJ, bsJ] =>
      let f ← fJ.getNat?
      if m.contains f then throw s!"own.cert.borrows: duplicate entry for f{f}"
      let bs ← borrowMask? bsJ
      pure (m.insert f bs)
    | _ => throw "own.cert.borrows: expected [funId, [0|1, ...]]") .leaf

def uniqMap (uniqs : UniqSigs) : Json :=
  arr (uniqs.toList.filterMap fun (f, (us, retU)) =>
    if us.any id || retU then
      some (arr [nat f, borrowMask us, nat (if retU then 1 else 0)])
    else none)

def uniqMap? (j : Json) : Except String UniqSigs := do
  let items ← getArr j
  items.foldlM (fun m item => do
    match ← getArr item with
    | [fJ, usJ, rJ] =>
      let f ← fJ.getNat?
      if m.contains f then throw s!"own.cert.uniqs: duplicate entry for f{f}"
      let us ← borrowMask? usJ
      let retU ← match ← rJ.getNat? with
        | 0 => pure false
        | 1 => pure true
        | _ => throw "own.cert.uniqs: expected 0 or 1 return uniqueness flag"
      pure (m.insert f (us, retU))
    | _ => throw "own.cert.uniqs: expected [funId, [0|1, ...], 0|1]") .leaf

def hasReuseMap (bodies : Src.NatMap Code) : Bool :=
  bodies.toList.any fun (_, c) => 0 < slotBound c

def encode (bodies : Src.NatMap Code) : Json := arr [str format, bodyMapAutoWith [] bodies]

def encodeWith (bodies : Src.NatMap Code) (borrows : BorrowSigs) : Json :=
  if borrows.toList.any (fun p => p.2.any id) then
    arr [str formatV2, bodyMapAutoWith [] bodies, borrowMap borrows]
  else
    encode bodies

def encodeFull (F : Fir.Program) (bodies : Src.NatMap Code) (borrows : BorrowSigs)
    (uniqs : UniqSigs) : Json :=
  if hasReuseMap bodies || uniqs.toList.any (fun p => p.2.1.any id || p.2.2) then
    arr [str formatV3, bodyMapAutoWith F.ctors bodies, borrowMap borrows, uniqMap uniqs]
  else
    encodeWith bodies borrows

/-- The big-`Nat` mode's certificate for a map placed in the mode: v3's layout under `formatNatCells`,
whatever the map holds (the tag, not the content, carries the mode). -/
def encodeNatCells (F : Fir.Program) (bodies : Src.NatMap Code) (borrows : BorrowSigs)
    (uniqs : UniqSigs) : Json :=
  arr [str formatNatCells, bodyMapAutoWith F.ctors bodies, borrowMap borrows, uniqMap uniqs]

def toText (bodies : Src.NatMap Code) : String := (encode bodies).compress

/-! ## The certificate's text form

`Proposal.ofJson` reads the text form once, at the certificate boundary; nothing is proved about it.
It spends depth fuel at most as `code?` does, so it refuses no certificate on depth that the check
would admit. A body map is written as `bodyMapAutoWith` writes one: nested (`skel`, a `.seq` block
step by step), or past `streamEncodeDepthThreshold` as token streams (`skelStreamAcc`), whose runs
of steps read back as `.seq` blocks. -/

def flag? (what : String) (j : Json) : Except String Bool := do
  match ← j.getNat? with
  | 0 => pure false
  | 1 => pure true
  | _ => throw s!"{what}: expected 0 or 1 unique flag"

def flag (b : Bool) : Json := nat (if b then 1 else 0)

def step? (j : Json) : Except String Step :=
  match j with
  | .str "bind" => pure .bind
  | .str "ensureUnique" => pure .ensureUnique
  | j => do
    match ← getArr j with
    | [.str "act", a] => return .act (← action? a)
    | [.str "reset", sJ, xJ, ciJ, fsJ, uJ] =>
      return .reset (← sJ.getNat?) (← xJ.getNat?) (← ciJ.getNat?) (← (← getArr fsJ).mapM optVar?)
        (← flag? "own.cert.reset" uJ)
    | [.str "reuse", sJ, uJ] => return .reuse (← sJ.getNat?) (← flag? "own.cert.reuse" uJ)
    | [.str "dropSlot", sJ] => return .dropSlot (← sJ.getNat?)
    | _ => throw "own.cert.shape: unknown ownership step"

def step : Step → Json
  | .act a => arr [str "act", action a]
  | .bind => str "bind"
  | .reset s x ci fs u => arr [str "reset", nat s, nat x, nat ci, arr (fs.map optVar), flag u]
  | .reuse s u => arr [str "reuse", nat s, flag u]
  | .dropSlot s => arr [str "dropSlot", nat s]
  | .ensureUnique => str "ensureUnique"

/-- The nested form of a step followed by `k`. -/
def stepNode : Step → Json → Json
  | .act a, k => arr [str "act", action a, k]
  | .bind, k => arr [str "bind", k]
  | .reset s x ci fs u, k => arr [str "reset", nat s, nat x, nat ci, arr (fs.map optVar), flag u, k]
  | .reuse s u, k => arr [str "reuse", nat s, flag u, k]
  | .dropSlot s, k => arr [str "dropSlot", nat s, k]
  | .ensureUnique, k => arr [str "ensureUnique", k]

mutual
def skel? : Nat → Json → Except String Skel
  | 0, _ => throw "own.cert.depth: decoding depth exhausted"
  | fuel + 1, j => do
    match ← getArr j with
    | [.str "act", a, k] => return .act (← action? a) (← skel? fuel k)
    | [.str "bind", k] => return .bind (← skel? fuel k)
    | [.str "reset", sJ, xJ, ciJ, fsJ, uJ, kJ] =>
      return .reset (← sJ.getNat?) (← xJ.getNat?) (← ciJ.getNat?) (← (← getArr fsJ).mapM optVar?)
        (← flag? "own.cert.reset" uJ) (← skel? fuel kJ)
    | [.str "reuse", sJ, uJ, kJ] =>
      return .reuse (← sJ.getNat?) (← flag? "own.cert.reuse" uJ) (← skel? fuel kJ)
    | [.str "dropSlot", sJ, kJ] => return .dropSlot (← sJ.getNat?) (← skel? fuel kJ)
    | [.str "ensureUnique", kJ] => return .ensureUnique (← skel? fuel kJ)
    | [.str "join", captured, b, k] => return .join (← nats captured) (← skel? fuel b) (← skel? fuel k)
    | [.str "jump"] => return .jump
    | [.str "case", branches, fallback] =>
      return .case (← skels? fuel (← getArr branches)) (← optSkel? fuel fallback)
    | [.str "return"] => return .ret
    | [.str "tail"] => return .tail
    | [.str "trap"] => return .trap
    | _ => throw "own.cert.shape: unknown ownership node"
def skels? : Nat → List Json → Except String (List Skel)
  | _, [] => pure []
  | 0, _ :: _ => throw "own.cert.depth: alternative decoding depth exhausted"
  | fuel + 1, j :: js => return (← skel? fuel j) :: (← skels? fuel js)
def optSkel? : Nat → Json → Except String (Option Skel)
  | _, .null => pure none
  | 0, _ => throw "own.cert.depth: optional decoding depth exhausted"
  | fuel + 1, j => return some (← skel? fuel j)
end

/-- A straight-line step token of a stream, or `none` for a control token. -/
def streamStep? (tok : Json) : Except String (Option Step) :=
  match tok with
  | .str "bind" | .str "ensureUnique" => return some (← step? tok)
  | .arr a =>
    match a.toList with
    | .str "act" :: _ | .str "reset" :: _ | .str "reuse" :: _ | .str "dropSlot" :: _ =>
      return some (← step? tok)
    | _ => pure none
  | _ => pure none

/-- The longest run of step tokens at the head of `toks` (tail-recursive): the steps in reverse
and the tokens after them. -/
def streamSteps : List Json → List Step → Except String (List Step × List Json)
  | [], acc => pure (acc, [])
  | tok :: rest, acc => do
    match ← streamStep? tok with
    | some st => streamSteps rest (st :: acc)
    | none => pure (acc, tok :: rest)

mutual
/-- Read one body from the head of a token stream: a run of steps (a `.seq` block when non-empty)
and the control node that ends it, and the tokens after the body. -/
def streamSkel? : Nat → List Json → Except String (Skel × List Json)
  | 0, _ => throw "own.cert.depth: decoding depth exhausted"
  | fuel + 1, toks => do
    let (revSteps, toks) ← streamSteps toks []
    let (tl, rest) ← match toks with
      | .str "jump" :: rest => pure (Skel.jump, rest)
      | .str "return" :: rest => pure (Skel.ret, rest)
      | .str "tail" :: rest => pure (Skel.tail, rest)
      | .str "trap" :: rest => pure (Skel.trap, rest)
      | tok :: rest => do
        match ← getArr tok with
        | [.str "case", nJ, dJ] =>
          let (alts, rest) ← streamSkels? fuel (← nJ.getNat?) rest
          match ← dJ.getNat? with
          | 0 => pure (Skel.case alts none, rest)
          | 1 =>
            let (d, rest) ← streamSkel? fuel rest
            pure (Skel.case alts (some d), rest)
          | _ => throw "own.cert.case: expected 0 or 1 default flag"
        | [.str "join", captured] =>
          let (b, rest) ← streamSkel? fuel rest
          let (k, rest) ← streamSkel? fuel rest
          pure (Skel.join (← nats captured) b k, rest)
        | _ => throw "own.cert.shape: unknown ownership token"
      | [] => throw "own.cert.stream: the stream ends inside a body"
    return (if revSteps.isEmpty then tl else .seq revSteps.reverse tl, rest)
def streamSkels? : Nat → Nat → List Json → Except String (List Skel × List Json)
  | _, 0, toks => pure ([], toks)
  | 0, _ + 1, _ => throw "own.cert.depth: alternative decoding depth exhausted"
  | fuel + 1, n + 1, toks => do
    let (sk, toks) ← streamSkel? fuel toks
    let (sks, toks) ← streamSkels? fuel n toks
    return (sk :: sks, toks)
end

/-- One body-map value: a `["stream", tokens]` body, `null`, or a nested body. -/
def bodySkel? (fuel : Nat) (value : Json) : Except String (Option Skel) :=
  match getArr value with
  | .ok [.str "stream", .arr toks] => do
    let (sk, rest) ← streamSkel? fuel toks.toList
    unless rest.isEmpty do throw "own.cert.stream: tokens after the body"
    return some sk
  | _ => optSkel? fuel value

mutual
def skel : Skel → Json
  | .seq steps tl => steps.foldr stepNode (skel tl)
  | .act a k => stepNode (.act a) (skel k)
  | .bind k => stepNode .bind (skel k)
  | .reset s x ci fs u k => stepNode (.reset s x ci fs u) (skel k)
  | .reuse s u k => stepNode (.reuse s u) (skel k)
  | .dropSlot s k => stepNode (.dropSlot s) (skel k)
  | .ensureUnique k => stepNode .ensureUnique (skel k)
  | .join captured b k => arr [str "join", toJson captured, skel b, skel k]
  | .jump => arr [str "jump"]
  | .case alts dflt => arr [str "case", arr (skels alts), optSkel dflt]
  | .ret => arr [str "return"]
  | .tail => arr [str "tail"]
  | .trap => arr [str "trap"]
def skels : List Skel → List Json
  | [] => []
  | sk :: sks => skel sk :: skels sks
def optSkel : Option Skel → Json
  | none => .null
  | some sk => skel sk
end

mutual
def skelStreamAcc : Skel → Array Json → Array Json
  | .seq steps tl, acc => skelStreamAcc tl (steps.foldl (fun acc st => acc.push (step st)) acc)
  | .act a k, acc => skelStreamAcc k (acc.push (step (.act a)))
  | .bind k, acc => skelStreamAcc k (acc.push (step .bind))
  | .reset s x ci fs u k, acc => skelStreamAcc k (acc.push (step (.reset s x ci fs u)))
  | .reuse s u k, acc => skelStreamAcc k (acc.push (step (.reuse s u)))
  | .dropSlot s k, acc => skelStreamAcc k (acc.push (step (.dropSlot s)))
  | .ensureUnique k, acc => skelStreamAcc k (acc.push (step .ensureUnique))
  | .join captured b k, acc =>
    skelStreamAcc k (skelStreamAcc b (acc.push (arr [str "join", toJson captured])))
  | .jump, acc => acc.push (str "jump")
  | .case alts dflt, acc =>
    optSkelStreamAcc dflt (skelsStreamAcc alts (acc.push (arr [str "case", nat alts.length,
      flag dflt.isSome])))
  | .ret, acc => acc.push (str "return")
  | .tail, acc => acc.push (str "tail")
  | .trap, acc => acc.push (str "trap")
def skelsStreamAcc : List Skel → Array Json → Array Json
  | [], acc => acc
  | sk :: sks, acc => skelsStreamAcc sks (skelStreamAcc sk acc)
def optSkelStreamAcc : Option Skel → Array Json → Array Json
  | none, acc => acc
  | some sk, acc => skelStreamAcc sk acc
end

mutual
/-- Whether the nested form of `sk` (`skel`) exceeds `b` levels, as `codeExceedsDepth` counts. -/
def skelExceedsDepth (b : Nat) : Skel → Bool
  | .seq steps tl => b ≤ steps.length || skelExceedsDepth (b - steps.length) tl
  | .act _ k | .bind k | .reset _ _ _ _ _ k | .reuse _ _ k | .dropSlot _ k | .ensureUnique k =>
    b == 0 || skelExceedsDepth (b - 1) k
  | .join _ body k => b == 0 || skelExceedsDepth (b - 1) body || skelExceedsDepth (b - 1) k
  | .case alts dflt => b == 0 || skelsExceedDepth (b - 1) alts || optSkelExceedsDepth (b - 1) dflt
  | .jump | .ret | .tail | .trap => b == 0
def skelsExceedDepth (b : Nat) : List Skel → Bool
  | [] => false
  | sk :: sks => skelExceedsDepth b sk || skelsExceedDepth b sks
def optSkelExceedsDepth (b : Nat) : Option Skel → Bool
  | none => false
  | some sk => skelExceedsDepth b sk
end

/-- Whether the nested form of `m` exceeds `b` levels, as `bodyMapExceedsDepth` counts. -/
def skelMapExceedsDepth (b : Nat) : SkelMap → Bool
  | m =>
    match b with
    | 0 => true
    | b' + 1 =>
      match m with
      | .leaf => false
      | .node v z o => optSkelExceedsDepth b' v || skelMapExceedsDepth b' z || skelMapExceedsDepth b' o

def skelMap? : Nat → Json → Except String SkelMap
  | 0, _ => throw "own.cert.depth: function-map decoding depth exhausted"
  | fuel + 1, j => do
    match ← getArr j with
    | [.str "leaf"] => return .leaf
    | [.str "node", value, zero, one] =>
      return .node (← bodySkel? fuel value) (← skelMap? fuel zero) (← skelMap? fuel one)
    | _ => throw "own.cert.functions: expected a leaf or node of the function map"

def skelMapNested : SkelMap → Json
  | .leaf => arr [str "leaf"]
  | .node value zero one => arr [str "node", optSkel value, skelMapNested zero, skelMapNested one]

def skelMapStream : SkelMap → Json
  | .leaf => arr [str "leaf"]
  | .node value zero one =>
    arr [str "node", (match value with
        | none => .null
        | some sk => arr [str "stream", Json.arr (skelStreamAcc sk #[])]),
      skelMapStream zero, skelMapStream one]

/-- A body map in the form `bodyMapAutoWith` writes for the same code. -/
def skelMap (m : SkelMap) : Json :=
  if skelMapExceedsDepth streamEncodeDepthThreshold m then skelMapStream m else skelMapNested m

def Proposal.ofJson (j : Json) : Except String Proposal := do
  match ← getArr j with
  | [.str version, bodies] =>
    if version == Format.v1.tag then return { format := .v1, bodies := ← skelMap? maxDepth bodies }
    else throw "own.cert.version: unsupported wire format"
  | [.str version, bodies, borrows] =>
    if version == formatV2 then
      return { format := .v2, bodies := ← skelMap? maxDepth bodies, borrows := ← borrowMap? borrows }
    else throw "own.cert.version: unsupported wire format"
  | [.str version, bodies, borrows, uniqs] =>
    let fmt ← if version == formatV3 then pure Format.v3
      else if version == formatNatCells then pure Format.natCells
      else throw "own.cert.version: unsupported wire format"
    return { format := fmt, bodies := ← skelMap? maxDepth bodies, borrows := ← borrowMap? borrows,
             uniqs := ← uniqMap? uniqs }
  | _ => throw "own.cert.envelope: expected version and complete body map"

def Proposal.toJson (p : Proposal) : Json :=
  match p.format with
  | .v1 => arr [str Format.v1.tag, skelMap p.bodies]
  | .v2 => arr [str formatV2, skelMap p.bodies, borrowMap p.borrows]
  | fmt => arr [str fmt.tag, skelMap p.bodies, borrowMap p.borrows, uniqMap p.uniqs]

/-- `Proposal.ofJson` of a certificate's text, with the text limits every certificate reader
applies. -/
def Proposal.ofText (text : String) : Except String Proposal := do
  Src.Hints.checkJsonText text
  Proposal.ofJson (← Json.parse text)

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
