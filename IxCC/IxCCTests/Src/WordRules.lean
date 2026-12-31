import IxCCTests.Src.Steps
import IxCCTests.Support.Bound
import IxCC.Lam.Erase.Val

/-! F6w, the fixed-width word rule of SrcEval (stage W1), on Lean 4.37.1's own word operations
(`fixtures/ixon-v4/src-words`, every operation of every width, compiled with
`ix compile --equations`).

* **The meaning lemma as a tested property** (`fireWord_refines_delta` of the data-types plan):
  for every primitive operation of every width, on every pair (or every one) of the boundary
  numbers below the width's size (`0`, `1`, around the shift widths, the top bit, the maximum),
  and `ofNat` on literals around every size, the rule's result (`Program.wordValue`) and SrcEval's
  own δ-run of the pinned constant's stored reference body under today's rules (no word entry in
  the table) are values SrcEval cannot tell apart: two towers of one width with one number, or one
  literal. Every case of the harness, not a sample.
* **Out-of-range towers are stuck** (`outOfRange`): F6w reads a tower only when its number is
  below the width's size, so on a tower at or above it (which only a false proof builds) every
  primitive operation is stuck, where the reference body would compute.
* **The table**: with words enabled, the front end makes every primitive operation the root
  reaches a `word` entry (the sidecar's `theorems` list names each stored equation and
  `checkWord` accepts it; `proposals` checks that nothing else makes one); with words off, none.
  Erasure emits a word entry as the Lam word primitive `Lam.Prim.word w op` (stage W1).
* **The hint** (`hints`): with words off, every primitive operation the program reaches at run
  time is named by an admission-time hint (`Table.wordHints`) that says how to get its entry;
  with words on, none is; the table builder reports no word diagnostic without a proposal.
* **A tampered word theorem is refused** (`tampered`), and where: the closure re-encoded with
  `UInt64.add`'s proposal naming a new record whose proof is ill-typed, whose proof is a
  non-standard axiom, or whose statement has its two sides swapped, is refused at ingress (the
  certified kernel's acceptance of the whole closure, stage `kernel`); a theorem with the right
  statement whose proof reaches a non-standard axiom, put past the kernel at the Src level, is
  refused by `checkWord` (its `checkAxiomClosure` walks the proof); another operation's theorem is
  refused by `checkWord`'s statement comparison (`proposals`).
* **Runs**: every root on every operation and boundary pair returns the same value with words on
  and off, that value is `WordOp.eval`'s (which `Words` compares with Lean's C implementations),
  and the run with words on makes fewer SrcEval steps than the reference bodies. -/

namespace IxCCTests.Src.WordRules

open IxCC IxCC.Src IxCCTests.Src
open IxCC.Sem (Result)

def dir : System.FilePath := fixtures / "src-words"

/-- The roots, one per width. -/
def roots : List (String × Width) :=
  [("Words.u8", .w8), ("Words.u16", .w16), ("Words.u32", .w32), ("Words.u64", .w64)]

/-- Boundary numbers below the width's size. -/
def bnd (w : Width) : List Nat :=
  ([0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 255, 256, 65535, 65536,
    0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000,
    0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF] : List Nat).filter (· < w.size)

/-- `ofNat`'s literals, around every size. -/
def ofNatArgs : List Nat :=
  [0, 1, 255, 256, 65536, 0xFFFFFFFF, 0x100000000, 0xFFFFFFFFFFFFFFFF, 0x10000000000000000,
    0x10000000000000001]

/-- Values SrcEval cannot tell apart, for words: two towers of one width with one number, or
one literal (parameters and proofs are never read). -/
def wordEq (p : Program) (v v' : Value) : Bool :=
  (Width.all.any fun w => match p.asWord? w v, p.asWord? w v' with
    | some n, some n' => n == n'
    | _, _ => false) ||
  (match v, v' with
    | .lit n, .lit n' => n == n'
    | _, _ => false)

/-- SrcEval's δ-run of constant `c` on argument values, under the program's table. -/
def deltaRun (p : Program) (k : Nat) (c : CId) (args : List Value) : Result Value :=
  match evalConst p k [] c with
  | .ok f => applyAll p k f (args.map .val)
  | r => r

/-- The argument lists of an operation. -/
def cases (p : Program) (w : Width) (op : WordOp) : List (List Value) :=
  let word := fun n => (p.mkWord? w n).getD (.lit n)
  if op == .ofNat then ofNatArgs.map fun a => [.lit a]
  else if op.arity == 1 then (bnd w).map fun a => [word a]
  else (bnd w).flatMap fun a => (bnd w).map fun b => [word a, word b]

/-- The harness at one width: the number of cases, and the first mismatches. -/
def harness (p : Program) (w : Width) (clock : Nat) : Nat × List String := Id.run do
  let mut n := 0
  let mut bad : List String := []
  for op in WordOp.primitives w do
    match Table.wordOpId p w op with
    | none => bad := bad ++ [s!"{op.leanName w}: not in the closure"]
    | some c =>
      for args in cases p w op do
        n := n + 1
        let ok := match p.wordValue w op args, deltaRun p clock c args with
          | .ok v, .ok v' => wordEq p v v'
          | _, _ => false
        if !ok && bad.length < 5 then
          bad := bad ++ [s!"{op.leanName w} {args.map (fun v => (p.asWord? w v, v.shape))}"]
  return (n, bad)

/-- Numbers at or above a width's size (a tower around one is built only by a false proof of
`Fin.mk`'s bound), and in-range partners. -/
def outs (w : Width) : List Nat := [w.size, w.size + 1, 2 * w.size - 1, 2 ^ 65 + 3]
def ins (w : Width) : List Nat := [0, 1, w.size - 1]

/-- **F6w is stuck on an out-of-range tower** (`asWord?` reads a tower only below its width's
size): every primitive operation but `ofNat` (whose argument is a literal, reduced at any size),
with an out-of-range tower in any argument position and the other argument in range or not, is
stuck; `asWord?` reads none of those towers and reads each in-range partner. Returns the number of
cases, how many of them SrcEval's δ-run of the reference body (no word entry) evaluates to a value
(the body does not look at the bound, so the rule is stuck where the body computes, never
different where the rule fires), and the first failures. -/
def outOfRange (p : Program) (w : Width) (clock : Nat) : Nat × Nat × List String := Id.run do
  let word := fun n => (p.mkWord? w n).getD (.lit n)
  let mut n := 0
  let mut delta := 0
  let mut bad : List String := []
  for x in outs w do
    if p.asWord? w (word x) != none then bad := bad ++ [s!"{w.name}: asWord? reads {x}"]
  for x in ins w do
    if p.asWord? w (word x) != some x then bad := bad ++ [s!"{w.name}: asWord? does not read {x}"]
  for op in (WordOp.primitives w).filter (· != .ofNat) do
    match Table.wordOpId p w op with
    | none => bad := bad ++ [s!"{op.leanName w}: not in the closure"]
    | some c =>
      let args : List (List Value) :=
        if op.arity == 1 then (outs w).map fun x => [word x]
        else (outs w).flatMap fun x =>
          [[word x, word x]] ++ (ins w).flatMap fun y => [[word x, word y], [word y, word x]]
      for as in args do
        n := n + 1
        if !(p.wordValue w op as matches .stuck) && bad.length < 5 then
          bad := bad ++ [s!"{op.leanName w} {as.map (·.shape)}: not stuck"]
        if deltaRun p clock c as matches .ok _ then delta := delta + 1
  return (n, delta, bad)

/-- A root's value on `(op, a, b)` with words on and off, and the value `eval` gives. -/
def opNumber : WordOp → Width → Option Nat
  | .add, _ => some 0 | .sub, _ => some 1 | .mul, _ => some 2 | .div, _ => some 3
  | .mod, _ => some 4 | .land, _ => some 5 | .lor, _ => some 6 | .xor, _ => some 7
  | .shiftLeft, _ => some 8 | .shiftRight, _ => some 9 | .complement, _ => some 10
  | .neg, _ => some 11 | .decEq, _ => some 12 | .decLt, _ => some 13 | .decLe, _ => some 14
  | .convert t, w =>
    let others := Width.all.filter (· ≠ w)
    (others.idxOf? t).map (15 + ·)
  | _, _ => none

/-- The word entries of a table. -/
def wordEntries (p : Program) (t : Table) : List (CId × Width × WordOp × CId) :=
  (List.range p.size).filterMap fun c =>
    match t.resolveOf c with
    | some (.word w op thm) => some (c, w, op, thm)
    | _ => none

mutual
/-- The word primitives a Lam term applies. -/
partial def termWords : IxCC.Lam.Term → List (Width × WordOp)
  | .prim (.word w op) args => (w, op) :: args.flatMap termWords
  | .prim _ args | .con _ args => args.flatMap termWords
  | .lam _ _ b | .tick b | .proj _ _ b => termWords b
  | .app f x _ | .letE _ f x => termWords f ++ termWords x
  | .case s alts d => termWords s ++ alts.flatMap altWords ++ (d.map termWords).getD []
  | _ => []
partial def altWords : IxCC.Lam.Alt → List (Width × WordOp)
  | .mk _ _ b => termWords b
end

/-- The distinct word primitives of a Lam program. -/
def lamWords (L : IxCC.Lam.Program) : List (Width × WordOp) :=
  (L.globalList.flatMap fun (_, g) => termWords g.body).eraseDups

/-- **The hint** (stage W1): with words off, an admission-time hint for every primitive word
operation the program reaches at run time (the four roots reach the 68), naming the operation
and how to make it a primitive; with words on (every one an entry), none. -/
def hints (a : Assert) (off on : Loaded) : IO Unit := do
  expectEq a off.wordHints.size 68
    s!"words off: a hint per reached primitive operation ({off.wordHints.size})"
  expect a (off.wordHints.all fun d => d.code == "hint" &&
      (d.message.splitOn Table.wordEquationsAdvice).length == 2 &&
      (d.name.map fun n => decide ((d.message.splitOn n).length > 1)).getD false)
    s!"each hint names its operation and the flag: {(off.wordHints.toList.take 2).map (·.message)}"
  expectEq a on.wordHints.size 0 s!"words on: no hint ({(on.wordHints.toList.take 2).map (·.message)})"
  -- the one line `ixcc compile` prints on standard error
  let names := (off.wordHints.toList.take 3).filterMap (·.name)
  let three := ", ".intercalate names
  let one := ", ".intercalate (names.take 1)
  expectEq a (Table.wordHintLine off.wordHints)
    (some s!"hint: 68 word operations are reached at run time without an accepted word equation \
      and run their reference bodies ({three} and 65 more): {Table.wordEquationsAdvice}")
    "the hint line for 68 operations"
  expectEq a (Table.wordHintLine (off.wordHints.extract 0 1))
    (some s!"hint: 1 word operation is reached at run time without an accepted word equation \
      and runs its reference body ({one}): {Table.wordEquationsAdvice}")
    "the hint line for one operation"
  expectEq a (Table.wordHintLine on.wordHints) none "no hint line without a hint"

private def pinnedWordAddr (pins : Pins) (w : Width) (op : WordOp) : Option Ixon.Address :=
  (pins.wordOps.lookup (w, op)).map Pinned.addrOfNat

private def findWordProp (pins : Pins) (props : Array Proposal) (w : Width) (op : WordOp) : Option Proposal :=
  (pinnedWordAddr pins w op).bind fun addr => props.find? fun q => q.kind == .word && q.subject == addr

/-- The fresh fixture with word equations contains two candidate theorems for
`UInt8.toNat`. Check both statements and the complete selection in either order. -/
private def checkToNat (a : Assert) (cfg : Table.Config) (p : Program) (props : Array Proposal)
    (entries : List (CId × Width × WordOp × CId)) : IO Unit := do
  let some subject := pinnedWordAddr p.known.pins .w8 .toNat
    | throw (IO.userError "UInt8.toNat has no role-table pin")
  let some valid := Ixon.Address.fromString
      "7340bd72dcde9cd47e0a92c1fe113db116054056b65bc023024d39d7262e0e2b4f7e0c693c69a4f00fae5650160711197b6cdd6fb126f11c3bcedac29a1c4044"
    | throw (IO.userError "invalid UInt8.toNat equation address")
  let some other := Ixon.Address.fromString
      "5f400afc81b584c54b82f8b89db86f5c5c2f3584e1c6f6eaf6d981b612b7a49aad2d4683e62e03af40d6f8b7098d800a95c2a1d6fa7deaa8006eee011c58019e"
    | throw (IO.userError "invalid UInt8.toNat alternative address")
  let candidates := props.filter (fun q => q.kind == .word && q.subject == subject)
  expect a (candidates.size == 2 && valid != other &&
      candidates.any (·.theorem? == some valid) && candidates.any (·.theorem? == some other))
    "exactly the two recorded candidates for UInt8.toNat"
  let index := Table.addrIndex p
  let some f := index.get? subject | throw (IO.userError "missing UInt8.toNat")
  let some yes := index.get? valid | throw (IO.userError "missing UInt8.toNat equation")
  let some no := index.get? other | throw (IO.userError "missing UInt8.toNat alternative")
  let msg := "word: the theorem does not state UInt8.toNat's equation"
  expect a (Table.checkWord cfg p f .w8 .toNat yes matches .ok _)
    "the stored UInt8.toNat equation passes checkWord"
  match Table.checkWord cfg p f .w8 .toNat no with
  | .error e => expectEq a e msg "the competing statement fails checkWord"
  | .ok _ => expect a false "the competing statement passed checkWord"
  for inputs in [props, props.reverse] do
    let (table, diags, stats) := Table.build cfg p inputs
    let rejected := diags.filter (·.message.startsWith "word:")
    expect a (rejected.size == 1 && rejected.any fun d =>
        d.code == "hint" && d.addr == some subject && d.message == msg)
      "only the competing UInt8.toNat statement is refused"
    expectEq a stats.wordAccepted.size 68 "68 word operations accepted in either order"
    expect a (table.resolveOf f == some (.word .w8 .toNat yes) && wordEntries p table == entries)
      "both orders select the same 68 operations and theorem addresses"

/-- **Where a word entry comes from: auto-discovered `word` proposals** (`AutoHints.discover`),
checked term-for-term by `Table.checkWord`. The fixture carries every primitive operation of every
width with its theorem (68); with them the table has 68 word entries, without them none (and no
table diagnostic: the hint is admission's, `hints`); a proposal whose theorem is another
operation's, or whose subject is not a pinned word operation, is refused with a diagnostic; the
JSON reader refuses an unknown kind. -/
def proposals (a : Assert) (p : Program) (props : Array Proposal) : IO Unit := do
  let words := props.filter (·.kind == .word)
  expectEq a words.size 69 "69 word candidates, including the competing UInt8.toNat statement"
  expectEq a (words.toList.map (·.subject)).eraseDups.length 68 "68 distinct word operations"
  let cfg : Table.Config := { words := true }
  let (t, _, _) := Table.build cfg p props
  expectEq a (wordEntries p t).length 68 "with the discovered proposals, 68 word entries"
  checkToNat a cfg p props (wordEntries p t)
  let others := props.filter (·.kind != .word)
  let (t0, d0, _) := Table.build cfg p others
  expectEq a (wordEntries p t0).length 0 "without word proposals, no word entry"
  expect a (d0.all fun d => !d.message.startsWith "word:")
    s!"without word proposals, no table diagnostic about words: {d0.map (·.message)}"
  -- the theorem of UInt64.add proposed for UInt64.sub, and the root proposed as a word operation
  match findWordProp p.known.pins words .w64 .add, findWordProp p.known.pins words .w64 .sub with
  | some add, some sub =>
    let swapped := others.push { sub with theorem? := add.theorem? } |>.push add
    let (t1, d1, _) := Table.build cfg p swapped
    let subId := (Table.addrIndex p).get? sub.subject
    expect a (subId.isSome && (wordEntries p t1).all (some ·.1 != subId))
      "another operation's theorem is refused"
    expect a (d1.any (·.message.startsWith "word: the theorem does not state")) "with a diagnostic"
    let bogus := others.push { add with subject := add.theorem?.getD add.subject }
    let (t2, d2, _) := Table.build cfg p bogus
    expectEq a (wordEntries p t2).length 0 "a subject that is not a pinned word operation is refused"
    expect a (d2.any (·.message == "word: the subject is not a pinned word operation"))
      "with a diagnostic"
  | _, _ => expect a false "discovered proposals name UInt64.add and UInt64.sub"
  let entry := fun (k : String) => Lean.Json.mkObj [("kind", k), ("subject", "x"),
    ("subject_address", toString add0), ("theorem", "y"), ("theorem_address", toString add0)]
  let sidecar := fun (k : String) => Lean.Json.mkObj [("format", "ixcc/k1-equations/1"),
    ("roots", Lean.Json.arr #[]), ("equations", Lean.Json.arr #[]),
    ("theorems", Lean.Json.arr #[entry k]), ("failures", Lean.Json.arr #[])]
  expect a ((Hints.ofK1Json (sidecar "word")).toOption.map (·.proposals.size) == some 1)
    "the reader takes a word theorem"
  expect a (Hints.ofK1Json (sidecar "csimp")).toOption.isNone "the reader refuses an unknown kind"
where
  add0 : Ixon.Address := Ixon.Address.replicate 7

/-! ### A tampered word theorem -/

/-- A `share` node resolved through the constant's sharing table (one level). -/
def unshare (c : Ixon.V3.Constant) : Ixon.V3.Expr → Ixon.V3.Expr
  | .share i => c.sharing[i.toNat]?.getD (.share i)
  | e => e

/-- The statement with its equation's two sides swapped: under the binders, `Eq T l r` becomes
`Eq T r l`. -/
partial def swapEq (c : Ixon.V3.Constant) (e : Ixon.V3.Expr) : Option Ixon.V3.Expr :=
  match unshare c e with
  | .all d b => (swapEq c b).map (.all d ·)
  | .app f r =>
    match unshare c f with
    | .app g l => some (.app (.app g r) l)
    | _ => none
  | _ => none

/-- A replacement of a theorem record: the records to store first, and the new theorem. -/
abbrev Tamper := Ixon.V3.Constant → Ixon.V3.Env → Option (Ixon.V3.Env × Ixon.V3.Constant)

/-- The record itself (the control: re-stored, the same address). -/
def same : Tamper := fun c env => some (env, c)

/-- The proof replaced by the statement (a proposition, not a proof of itself). -/
def illTypedProof : Tamper := fun c env =>
  match c.info with
  | .defn d => some (env, { c with info := .defn { d with value := d.typ }, binders := #[] })
  | _ => none

/-- The proof replaced by a non-standard axiom of the same statement. -/
def axiomProof : Tamper := fun c env =>
  match c.info with
  | .defn d =>
    let (env, ax) := IxCCTests.IxonV3.Builder.store env
      { c with info := .axio ⟨false, d.lvls, d.typ⟩, binders := #[] }
    some (env, { c with info := .defn { d with value := .ref c.refs.size.toUInt64 #[] }
                        refs := c.refs.push ax, binders := #[] })
  | _ => none

/-- The statement's two sides swapped, the proof kept. -/
def swappedStatement : Tamper := fun c env =>
  match c.info with
  | .defn d => (swapEq c d.typ).map fun t =>
      (env, { c with info := .defn { d with typ := t }, binders := #[] })
  | _ => none

/-- The words closure with `subject`'s word theorem replaced by `t`'s record (stored under its
own address, the original kept), re-encoded by the suites' envelope writer and decoded again, and
the hints with `subject`'s word proposal naming the new record. -/
def tamper (pins : Pins) (env : Ixon.V3.Env) (hints : Hints) (w : Width) (op : WordOp) (t : Tamper) :
    IO (Ixon.V3.Env × Hints × Bool) := do
  let subject := op.leanName w
  let some subjAddr := pinnedWordAddr pins w op
    | throw (IO.userError s!"no pinned word address for {subject}")
  let some i := hints.proposals.findIdx? (fun p => p.kind == .word && p.subject == subjAddr)
    | throw (IO.userError s!"no word proposal for {subject}")
  let prop := hints.proposals[i]!
  let some ta := prop.theorem? | throw (IO.userError s!"{subject}: no theorem")
  let some raw := env.consts[ta]? | throw (IO.userError s!"{subject}: theorem not stored")
  let c ← IO.ofExcept ((Ixon.V3.decodeConstant raw).map (·.value))
  let some (env, c') := t c env | throw (IO.userError s!"{subject}: the tamper does not apply")
  let (env, a') := IxCCTests.IxonV3.Builder.store env c'
  let some bytes := IxCCTests.Support.Bound.bytes env
    | throw (IO.userError "the words closure is not role-bound")
  let env ← IO.ofExcept (Ixon.V3.decodeAnonymousEnv bytes)
  return (env, { hints with proposals := hints.proposals.set! i { prop with theorem? := some a' } },
    a' == ta)

/-- **A word theorem is read with its proof, and a tampered one is refused**, at the stage each
assertion names. The control (the record re-stored) loads with 68 word entries, each theorem read
with its proof (a proposal's theorem is a proof seed once its subject is reached), and the unread
marker in its place (the theorem recorded as read by statement) gets no entry; with `Words.u8`
the only root, `UInt64.add` and its theorem are not read at all. The three tampered closures are
refused by the kernel's acceptance at ingress; at the Src level, past the kernel, a theorem with
`UInt64.add`'s statement whose proof is a non-standard axiom gets no word entry, `checkWord`'s
`checkAxiomClosure` naming the axiom. -/
def tampered (a : Assert) : IO Unit := do
  let ixe := dir / "words.ixe"
  let bytes ← IO.FS.readBinFile ixe
  let env ← IO.ofExcept (Ixon.V3.decodeAnonymousEnv bytes)
  let roots ← IO.ofExcept (AutoHints.resolveRoots env (← rootSpecsFor ixe []))
  let pins ← match KernelFront.accept env with
    | .ok accepted => pure (KernelFront.pinsOfTable accepted.table)
    | .error e => throw (IO.userError e.render)
  let hints : Hints := { roots, proposals := AutoHints.discover env pins }
  let cfg : LoadConfig := { table := { words := true } }
  let load := fun (env : Ixon.V3.Env) (hints : Hints) => loadEnv cfg env hints
  -- the control: the same record, the same address, 68 word entries
  let (env0, hints0, sameAddr) ← tamper pins env hints .w64 .add same
  expect a sameAddr "tamper control: the re-stored record keeps its address"
  let control := load env0 hints0
  match control with
  | .ok l =>
    let p := l.program
    let entries := wordEntries p p.table
    expectEq a entries.length 68 "tamper control: the re-encoded closure has 68 word entries"
    -- every word entry's theorem was read with its proof (a proposal's theorem is a proof seed
    -- once its subject is reached), so `checkWord`'s `checkAxiomClosure` walked a proof, never
    -- the unread marker
    expect a (entries.all fun (_, _, _, thm) => !p.byStatement.contains thm &&
        match p.decl? thm with
        | some (.thm _ _ _ s) => s.expand != Term.unreadProof
        | _ => false)
      "every word entry's theorem is read with its proof"
    -- the unread marker, were a word theorem read by statement, is refused by `checkWord`
    match entries.find? fun (f, _, _, _) => some (p.addr f) == ((findWordProp pins hints.proposals .w64 .add).map (·.subject)) with
    | some (f, _, _, thm) =>
      let pb := { p with byStatement := p.byStatement.insert thm }
      let (t, d, _) := Table.build cfg.table pb hints.proposals
      expect a ((wordEntries pb t).all (·.1 != f))
        "a word theorem read by statement gets no word entry"
      expect a (d.any (·.message.startsWith "word: the equation was read by its statement"))
        "with checkWord's diagnostic"
      -- and `checkAxiomClosure` alone refuses it too
      expect a (Table.checkAxiomClosure pb thm matches .error _)
        "checkAxiomClosure refuses a theorem read by statement"
      expect a (Table.checkAxiomClosure p thm matches .ok _)
        "checkAxiomClosure accepts the theorem read with its proof"
    | none => expect a false "UInt64.add is a word entry"
  | .error d => expect a false s!"tamper control: refused ({d.code}: {d.message})"
  -- a word proposal whose subject is not reached is not read: with `Words.u8` the only root,
  -- `UInt64.add`'s theorem is not in the program, `UInt8.add`'s is, read with its proof
  let u8 := { hints with roots := hints.roots.filter (·.2 == some "Words.u8") }
  expectEq a u8.roots.size 1 "roots table names Words.u8"
  match load env u8 with
  | .ok l =>
    let p := l.program
    let index := Table.addrIndex p
    let thmOf := fun (w : Width) (op : WordOp) => (findWordProp pins hints.proposals w op).bind (·.theorem?)
    let subjOf := fun (w : Width) (op : WordOp) => (findWordProp pins hints.proposals w op).map (·.subject)
    expect a ((subjOf .w64 .add).all (fun x => (index.get? x).isNone) &&
        (thmOf .w64 .add).all (fun x => (index.get? x).isNone))
      "Words.u8 alone: UInt64.add and its theorem are not read"
    expect a ((thmOf .w8 .add).any fun x => match index.get? x with
        | some c => !p.byStatement.contains c
        | none => false)
      "Words.u8 alone: UInt8.add's theorem is read with its proof"
    let entries := wordEntries p p.table
    expect a ((WordOp.primitives .w8).all fun op => entries.any fun e => e.2.1 == .w8 && e.2.2.1 == op)
      "Words.u8 alone: every UInt8 primitive operation is a word entry"
    expect a (entries.all fun e => !(e.2.1 == .w64 && e.2.2.1 == .add))
      "Words.u8 alone: UInt64.add is not a word entry"
  | .error d => expect a false s!"Words.u8 alone: refused ({d.code}: {d.message})"
  let cases : List (String × Tamper) := [("an ill-typed proof", illTypedProof),
    ("a non-standard axiom as proof", axiomProof), ("the statement's sides swapped", swappedStatement)]
  for (label, t) in cases do
    let (env', hints', _) ← tamper pins env hints .w64 .add t
    match load env' hints' with
    | .ok _ => expect a false s!"tamper ({label}): accepted"
    | .error d =>
      expect a (d.code == "kernel")
        s!"tamper ({label}): refused at {d.code}, not at the kernel: {d.message}"
  -- past the kernel, at the Src level: `UInt64.add`'s statement, proved by a non-standard axiom
  match control with
  | .error _ => pure ()
  | .ok l =>
    let p := l.program
    let some add := findWordProp pins hints.proposals .w64 .add
      | expect a false "discovered proposals name UInt64.add"
    let index := Table.addrIndex p
    let some thm := add.theorem?.bind fun x => index.get? x
      | expect a false "UInt64.add's theorem read"
    match p.decl? thm with
    | some (.thm .safe 0 ty _) =>
      let push := fun (p : Program) (d : Decl) =>
        let c := p.size
        let ad := IxCCTests.Src.Builder.fakeAddr (c + 1000000)
        (p.push { ref := .member ad 0, addr := ad, decl := d }, c)
      let (p1, ax) := push p (.axio false 0 ty)
      let (p2, bad) := push p1 (Decl.thmOfTerm .safe 0 ty (.const ax []))
      let props := hints.proposals.map fun q =>
        if q.kind == .word && q.subject == add.subject then { q with theorem? := some (p2.addr bad) }
        else q
      let (t, d, _) := Table.build cfg.table p2 props
      let addId := (Table.addrIndex p2).get? add.subject
      expect a (addId.isSome && (wordEntries p2 t).all (some ·.1 != addId))
        "checkWord refuses a proof by a non-standard axiom"
      expect a (d.any (·.message.startsWith "theorem depends on a non-standard axiom"))
        s!"with checkAxiomClosure's diagnostic: {(d.map (·.message)).toList.take 3}"
    | _ => expect a false "UInt64.add's theorem is a safe level-monomorphic theorem"

/-! ### Erasure's word case on instances

What the proof of erasure's word case states (`Lam.Erase.Proof.word_value_sim` and its lemmas
`vr_word`, `vr_mkWord`, `wordUnboxAt_of_B`), tested on every case of the harness, in each root's
program **compiled alone** (`Steps.front`, as `ixcc compile --root` reads it): there the relevance
annotation covers a tower's constructors only through the word entries' runtime references
(`Src.Program.runtimeRefs`). -/

/-- The number a Lam value is, if a literal. -/
def litOf : Option IxCC.Lam.Val → Option Nat
  | some (.lit (.nat n)) => some n
  | _ => none

/-- The value a Lam result is, if one. -/
def okOf : IxCC.Sem.Result IxCC.Lam.Val → Option IxCC.Lam.Val
  | .ok v => some v
  | _ => none

/-- A wrong Lam meaning (the negative control): `sub` truncating instead of wrapping. -/
def truncSub (w : Width) (op : WordOp) (vs : List IxCC.Lam.Val) (K : IxCC.Lam.Known) : Option Nat :=
  match op, IxCC.Lam.natArgs vs with
  | .sub, some [a, b] => if a < w.size && b < w.size then some (a - b) else none
  | _, _ => litOf (okOf (IxCC.Lam.primResult K (.word w op) vs))

/-- Erasure's word case on every harness case and every out-of-range tower of width `w`, in a
root's program: where F6w gives a value, every argument it reads as a word erases to its number
(`vr_word`), its result erases (`eraseVal`) to exactly what the Lam word primitive gives on the
erased arguments (`word_value_sim`, through `vr_mkWord` for a tower); where F6w is stuck nothing is
owed (the Lam primitive is stuck too on an out-of-range number, counted). Returns the cases
related, the cases F6w is stuck on with how many of them the Lam primitive is stuck on, how many
cases the truncating `sub` gets wrong (must be some), and the first failures. -/
def lamCases (p : Program) (ch : Relevance.Checked) (w : Width) :
    Nat × Nat × Nat × Nat × List String := Id.run do
  let I := IxCC.Lam.Erase.Input.ofProgram p ch
  let K := I.lamKnown
  let word := fun n => (p.mkWord? w n).getD (.lit n)
  let mut related := 0
  let mut stuck := 0
  let mut lamStuck := 0
  let mut wrong := 0
  let mut bad : List String := []
  for op in WordOp.primitives w do
    let extra : List (List Value) :=
      if op == .ofNat then []
      else if op.arity == 1 then (outs w).map fun x => [word x]
      else (outs w).flatMap fun x => [[word x, word 1], [word 1, word x]]
    for args in cases p w op ++ extra do
      let vs := args.filterMap (IxCC.Lam.Erase.eraseVal I)
      let lam := IxCC.Lam.primResult K (.word w op) vs
      match p.wordValue w op args with
      | .ok v =>
        related := related + 1
        for x in args do
          if let some k := p.asWord? w x then
            if litOf (IxCC.Lam.Erase.eraseVal I x) != some k && bad.length < 5 then
              bad := bad ++ [s!"{op.leanName w}: the word {k} does not erase to its number"]
        let image := IxCC.Lam.Erase.eraseVal I v
        -- every result is a literal (a tower erases to its number, a `toNat` is one)
        if vs.length != args.length || (litOf image).isNone || litOf (okOf lam) != litOf image then
          if bad.length < 5 then
            bad := bad ++ [s!"{op.leanName w} {args.map (p.asWord? w ·)}: Lam {litOf (okOf lam)}, image {litOf image}"]
        if truncSub w op vs K != litOf image then wrong := wrong + 1
      | _ =>
        stuck := stuck + 1
        if okOf lam |>.isNone then lamStuck := lamStuck + 1
  return (related, stuck, lamStuck, wrong, bad)

/-- **The unboxing check in a root's program**: every word entry's towers (its width and its
result width) erase to their number (`Input.wordUnboxAtB`, what erasure checks before it emits
the primitive); the failures. Control: `Fin.mk` taken with one field is refused. -/
def unboxCheck (p : Program) (ch : Relevance.Checked) : List String × Bool :=
  let I := IxCC.Lam.Erase.Input.ofProgram p ch
  let bad := (List.range p.size).filterMap fun c =>
    match p.table.resolveOf c with
    | some (.word w op _) =>
      if I.wordUnboxAtB w && I.wordUnboxAtB (op.resultWidth w) then none else some (op.leanName w)
    | _ => none
  (bad, I.known.finMk.isSome && !I.unboxesAt0B (I.known.finMk.getD 0) 1)

/-- Each root compiled alone: its program's unboxing check, and erasure's word case on every case
of the harness at its width. -/
def alone (a : Assert) : IO (List String) := do
  let ixe := dir / "words.ixe"
  let bytes ← IO.FS.readBinFile ixe
  let mut lines := []
  let mut total := 0
  for (root, w) in roots do
    let specs ← rootSpecsFor ixe [root]
    let (_, s) ← IO.ofExcept ((Steps.frontAuto bytes specs).mapError (·.render))
    let (bad, ctl) := unboxCheck s.src s.checked
    let entries := (List.range s.src.size).filter fun c => s.src.table.resolveOf c matches some (.word ..)
    expect a (!entries.isEmpty && bad.isEmpty) s!"{root} alone: the unboxing check fails at {bad}"
    expect a ctl s!"{root} alone: Fin.mk taken with one field is refused"
    let (n, st, lst, wrong, badL) := lamCases s.src s.checked w
    expect a badL.isEmpty s!"{root} alone: F6w and the Lam word primitive: {badL}"
    expect a (wrong > 0) s!"{root} alone: the truncating sub is caught"
    expectEq a lst st s!"{root} alone: where F6w is stuck, the Lam primitive is too"
    total := total + n
    lines := lines ++ [s!"{root} alone: {entries.length} word entries, the unboxing check holds; \
      {n} cases related, {st} stuck at both levels, the truncating sub wrong on {wrong}"]
  expectEq a total 21996 "erasure's word case: the harness's case count"
  return lines

def run (a : Assert) (verbose : Bool := false) : IO (List String) := do
  let mut lines : List String := []
  let t0 ← IO.monoMsNow
  let note := fun (s : String) => do
    if verbose then
      IO.println s!"    [{(← IO.monoMsNow) - t0} ms] {s}"
      (← IO.getStdout).flush
  let mut total := 0
  let mut totalOut := 0
  -- one load each way: all four roots, so the annotation covers every width
  let off ← loadFixture (dir / "words.ixe") [] { table := { words := false } }
  note "loaded, words off"
  let on ← loadFixture (dir / "words.ixe") [] { table := { words := true } }
  note "loaded, words on"
  -- erasure emits a word entry as the Lam word primitive (and accepts the program without)
  match IxCC.Lam.erase on.program on.checked with
  | .ok (L, _) =>
    expectEq a (lamWords L).length 68 "erasure emits the 68 word entries as Lam word primitives"
  | .error e => expect a false s!"erasure declines a word entry: {e.code}: {e.message}"
  expect a (IxCC.Lam.erase off.program off.checked).toOption.isSome
    "erasure accepts the program without word entries"
  hints a off on
  proposals a off.program off.hints.proposals
  note "the sidecar's word proposals"
  tampered a
  note "tampered word theorems"
  for (root, w) in roots do
    let rootOff ← rootNamed off root
    let rootOn ← rootNamed on root
    -- the harness, on the program without word entries
    expect a ((List.range off.program.size).all fun c =>
        !(off.program.table.resolveOf c matches some (.word ..)))
      s!"{root}: words off, no word entry"
    let (n, bad) := harness off.program w 100000
    expect a bad.isEmpty s!"{root}: F6w against the reference bodies: {bad}"
    note s!"{root}: harness"
    total := total + n
    -- an out-of-range tower: F6w stuck, at every operation and argument position
    let (no, nd, badOut) := outOfRange off.program w 100000
    expect a badOut.isEmpty s!"{root}: F6w on out-of-range towers: {badOut}"
    note s!"{root}: out-of-range towers"
    totalOut := totalOut + no
    lines := lines ++ [s!"{root}: {no} out-of-range cases stuck ({nd} evaluated by the reference body)"]
    -- the table with words on: every primitive operation the root reaches
    let entries := (List.range on.program.size).filterMap fun c =>
      match on.program.table.resolveOf c with
      | some (.word w' op _) => some (w', op)
      | _ => none
    for op in WordOp.primitives w do
      expect a (entries.contains (w, op)) s!"{root}: {op.leanName w} is a word entry"
    -- runs, on and off, against eval, at a few boundary pairs per operation
    let mut stepsOn := 0
    let mut stepsOff := 0
    for op in WordOp.ofWidth w do
      let some k := opNumber op w | continue
      for x in [0, 1, (bnd w).getLast!, w.size - 2] do
        for y in [0, 1, w.bits, (bnd w).getLast!] do
          let expected := (op.eval w x y).val
          let rOn ← runRoot on.program 100000 rootOn [k, x, y]
          let rOff ← runRoot off.program 100000 rootOff [k, x, y]
          expectEq a (natOf rOn) (some expected) s!"{root} {op.leanName w} {x} {y}, words on"
          expectEq a (natOf rOff) (some expected) s!"{root} {op.leanName w} {x} {y}, words off"
          let (_, tOn) := Steps.run on.program 100000 rootOn ([k, x, y].map .lit)
          let (_, tOff) := Steps.run off.program 100000 rootOff ([k, x, y].map .lit)
          stepsOn := stepsOn + tOn.charged
          stepsOff := stepsOff + tOff.charged
    expect a (stepsOn < stepsOff) s!"{root}: fewer steps with words on ({stepsOn} < {stepsOff})"
    lines := lines ++ [s!"{root}: {n} harness cases, {entries.length} word entries; " ++
      s!"steps {stepsOn} with words, {stepsOff} with the reference bodies"]
  expectEq a total 21996 "the harness's case count"
  expectEq a totalOut 1216 "the out-of-range case count"
  lines := lines ++ (← alone a)
  note "each root alone: erasure's word case"
  return lines

end IxCCTests.Src.WordRules
