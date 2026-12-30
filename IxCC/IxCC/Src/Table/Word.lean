import IxCC.Src.Table.Check

/-! # Word entries of the unfolding table (stage W1)

A `word w op thm` entry makes the constant pinned for the operation `op` at width `w` a special
head of SrcEval (rule F6w), its meaning the stored theorem `thm`. (A limb component of
`statementWordOps` is named by its statement instead of an address: the section "Limb components
pinned by their statement" below.) The check (`checkWord`) asks:
words are enabled (`Config.words`); `op` is one of the width's primitive operations; the constant
is at the operation's pinned address; and `thm` is a safe, level-monomorphic theorem, read with its
proof (a proposal's theorem is a proof seed of ingress once its subject is reached; one read by
statement, `Program.byStatement`, is refused, as `checkEqn` refuses it), with a standard-axiom
closure (`checkAxiomClosure` walks the proof), whose stored statement is, syntactically
(`Term.eqv`), the one `wordEqnType` builds from the program's pinned constants:

* a binary operation: `∀ x y : Nat, op (ofNat x) (ofNat y) = ofNat (spec x y)`;
* `complement`, `neg`: `∀ x : Nat, op (ofNat x) = ofNat (spec x)`;
* a conversion to width `w'`: `∀ x : Nat, op (ofNat x) = ofNat' (spec x)`, `ofNat'` the target's;
* `toNat`: `∀ x : Nat, toNat (ofNat x) = Nat.mod x size`;
* `ofNat`, the bridge: `∀ x (h : Nat.le (Nat.succ (Nat.mod x size)) size),
  ofNat x = UIntN.ofBitVec (BitVec.ofFin bits (Fin.mk size (Nat.mod x size) h))`;

where `spec` is `WordOp.eval`'s number as a term over `Nat`'s pinned operations, on the arguments
reduced first (`Nat.mod x size`), and reduced again where `eval` reduces (`add`, `sub`, `mul`,
`shiftLeft`, `neg`). `ix compile` adds exactly these theorems, by default with its equations
(`Ix.Compile.WordEquations`), and names each in its output's `theorems` list (kind `word`, subject
the operation), which the sidecar carries with addresses; the producer proposes the entry from
there (`Table.wordProposal`), never by searching the closure for a statement. The theorem fixes
what the pinned constant computes, so a wrong
pin cannot make a statement about the model false; the pin is what makes SrcEval's rule agree with
the constant's own body, which `tests-src` tests on Lean 4.34.1's bodies. -/

namespace IxCC.Src.Table

open IxCC.Ixon

/-- The constant at a pinned address. -/
def pinnedId (p : Program) (pin : Option Nat) : Option CId :=
  pin.bind fun n => p.lookup (Pinned.addrOfNat n)

/-- A `Nat` primitive's constant, through its pin. -/
def natOpId (p : Program) (op : PrimOp) : Option CId := pinnedId p (p.known.pins.prim? op)

/-- A word operation's constant, through its pin. -/
def wordOpId (p : Program) (w : Width) (op : WordOp) : Option CId :=
  pinnedId p (p.known.pins.wordOp? w op)

private def app (f a : Term) : Term := .app f a .strict .rel

private def app2 (f a b : Term) : Term := app (app f a) b

/-- `@Eq.{1} T a b`. -/
private def eqT (eq : CId) (T a b : Term) : Term :=
  app (app (app (.const eq [.succ .zero]) T) a) b

/-- **The statement a word entry's theorem must have** (the module docstring), over the
program's pinned constants; `none` if one of them is absent. -/
def wordEqnType (p : Program) (w : Width) (op : WordOp) : Option Term := do
  let natC ← p.known.nat
  let eqC ← p.known.eq
  let natT : Term := .const natC []
  let ofN ← wordOpId p w .ofNat
  let tyC ← pinnedId p (p.known.pins.wordTypes.lookup w)
  let nop := fun (o : PrimOp) (a b : Term) => do
    let c ← natOpId p o
    pure (app2 (.const c []) a b)
  let m : Term := .natLit w.size
  let bin := op.arity == 2
  let x : Term := if bin then .var 1 else .var 0
  let y : Term := .var 0
  let ofNx := app (.const ofN []) x
  let pi1 := fun (body : Term) => Term.pi {} natT body
  match op with
  | .ofNat =>
    let natLeC ← pinnedId p p.known.pins.natLe
    let succC ← p.known.natSucc
    let ctorC ← pinnedId p (p.known.pins.wordCtors.lookup w)
    let bvC ← pinnedId p p.known.pins.bitVecOfFin
    let finC ← pinnedId p p.known.pins.finMk
    let xm0 ← nop .mod (.var 0) m
    let xm1 ← nop .mod (.var 1) m
    let bound := app2 (.const natLeC []) (app (.const succC []) xm0) m
    let tower := app (.const ctorC [])
      (app2 (.const bvC []) (.natLit w.bits) (app (app2 (.const finC []) m xm1) (.var 0)))
    pure (pi1 (.pi {} bound (eqT eqC (.const tyC []) (app (.const ofN []) (.var 1)) tower)))
  | .toNat =>
    let k ← wordOpId p w .toNat
    let xm ← nop .mod x m
    pure (pi1 (eqT eqC natT (app (.const k []) ofNx) xm))
  | .decEq | .decLt | .decLe =>
    -- Word decisions (`UIntN.dec{Eq,Lt,Le}`) lower to `.eqn` entries via `decWordBoolRhs`,
    -- `decWordBody`, and `checkDecWord` below (avoiding `BitVec.toNat` → `Fin.val (2^w)` → `natPow`
    -- while keeping the 68 Stage-W1 primitive `.word` entries and downstream proofs intact).
    none
  | _ => do
    let k ← wordOpId p w op
    let xm ← nop .mod x m
    let ym ← nop .mod y m
    let red := fun (e : Term) => nop .mod e m
    let rhs ← match op with
      | .add => do red (← nop .add xm ym)
      | .sub => do red (← nop .add (← nop .sub m ym) xm)
      | .mul => do red (← nop .mul xm ym)
      | .div => nop .div xm ym
      | .mod => nop .mod xm ym
      | .land => nop .land xm ym
      | .lor => nop .lor xm ym
      | .xor => nop .xor xm ym
      | .shiftLeft => do red (← nop .shiftLeft xm (← nop .mod ym (.natLit w.bits)))
      | .shiftRight => do nop .shiftRight xm (← nop .mod ym (.natLit w.bits))
      | .complement => nop .xor (.natLit (w.size - 1)) xm
      | .neg => do red (← nop .sub m xm)
      | .convert w' => if w.bits ≤ w'.bits then pure xm else nop .mod xm (.natLit w'.size)
      | _ => none
    let w' := op.resultWidth w
    let tyC' ← pinnedId p (p.known.pins.wordTypes.lookup w')
    let ofN' ← wordOpId p w' .ofNat
    let lhs := if bin then app2 (.const k []) ofNx (app (.const ofN []) y) else app (.const k []) ofNx
    let body := eqT eqC (.const tyC' []) lhs (app (.const ofN' []) rhs)
    pure (if bin then pi1 (pi1 body) else pi1 body)

/-! ## Fixed-width word decisions (`WordOp.decEq`, `decLt`, `decLe`)

In Lean `v4.37.1`, `UIntN.decEq`, `UIntN.decLt`, and `UIntN.decLe` unfold through `BitVec.toNat`,
which applies `Fin.val (2 ^ w)` and pulls `Nat.pow` (`natPow`) into every program comparing words.
Lowering these 12 decisions through verified `.eqn` entries (`∀ a b : UIntN, UIntN.decOp a b =
@Decidable.intro _ (boolRhs a b) _`, where `boolRhs` compares `UIntN.toNat a` and `UIntN.toNat b`
via `Nat.beq` / `Nat.ble` / `Nat.succ`) eliminates `natPow` completely while preserving the 68
Stage-W1 `.word` primitives and all downstream erasure/recheck/grounding invariants.
See `IxCC.Src.Proof.WordDec` for the full `SrcEval` refinement soundness proof. -/

/-- The pure `Nat`-comparison `Bool` term for a fixed-width word decision under two `UIntN`
binders (`a = .var 1`, `b = .var 0`), using only `UIntN.toNat`, `Nat.beq`, `Nat.ble`, and
`Nat.succ` (never `Nat.pow`, `Nat.mul`, `Nat.div`, or `Nat.mod`):
* `.decEq` → `Nat.beq (toNat #1) (toNat #0)`
* `.decLt` → `Nat.ble (Nat.succ (toNat #1)) (toNat #0)`
* `.decLe` → `Nat.ble (toNat #1) (toNat #0)` -/
def decWordBoolRhs (p : Program) (w : Width) (op : WordOp) : Option Term := do
  let toNatC ← wordOpId p w .toNat
  let a : Term := .app (.const toNatC []) (.var 1) .strict .rel
  let b : Term := .app (.const toNatC []) (.var 0) .strict .rel
  match op with
  | .decEq =>
    let beqC ← natOpId p .beq
    pure (.app (.app (.const beqC []) a .strict .rel) b .strict .rel)
  | .decLt =>
    let bleC ← natOpId p .ble
    let succC ← p.known.natSucc
    pure (.app (.app (.const bleC []) (.app (.const succC []) a .strict .rel) .strict .rel) b .strict .rel)
  | .decLe =>
    let bleC ← natOpId p .ble
    pure (.app (.app (.const bleC []) a .strict .rel) b .strict .rel)
  | _ => none

/-- The lowered `.eqn` body for a fixed-width word decision:
`fun (a b : UIntN) => @Decidable.intro propTerm (decWordBoolRhs p w op) proofTerm`,
with `.type` relevance on `propTerm` and `.prf` relevance on `proofTerm`. -/
def decWordBody (p : Program) (w : Width) (op : WordOp) (decIntro : CId)
    (propTerm proofTerm : Term) : Option Term := do
  let tyC ← pinnedId p (p.known.pins.wordTypes.lookup w)
  let tyT : Term := .const tyC []
  let boolRhs ← decWordBoolRhs p w op
  let rhs :=
    Term.app
      (Term.app
        (Term.app (.const decIntro []) propTerm .strict .type)
        boolRhs .strict .rel)
      proofTerm .strict .prf
  pure (.lam {} tyT (.lam {} tyT rhs))

/-- Match a lowered decision RHS `@Decidable.intro propTerm boolTerm proofTerm` against
`decWordBoolRhs p w op`, verifying that `decIntro` is a level-0 constructor with 1 parameter
and 2 fields (`Decidable.intro`) and that `boolTerm` is syntactically equivalent (`Term.eqv`)
to `decWordBoolRhs p w op`. -/
def matchDecWordRhs (p : Program) (w : Width) (op : WordOp) (rhs : Term) :
    Option (CId × Term × Term) := do
  let expectedBool ← decWordBoolRhs p w op
  match rhs.spine with
  | (.const decIntro [], [(propTerm, _, _), (boolTerm, _, _), (proofTerm, _, _)]) =>
    match p.table.resolveOf decIntro, p.decl? decIntro with
    | none, some (.ctor true 0 _ 0 1 2 _) =>
      if boolTerm.eqv expectedBool then some (decIntro, propTerm, proofTerm) else none
    | _, _ => none
  | _ => none

/-- Check a fixed-width word decision equation `f a b = @Decidable.intro _ (boolRhs a b) _`
for `op ∈ [.decEq, .decLt, .decLe]` at width `w`: runs `checkEqn p f thm` (verifying `f`, `thm`,
axiom closure, binder domains, result type, and acyclicity) and confirms that the lowered body's
RHS matches `matchDecWordRhs p w op`. -/
def checkDecWord (p : Program) (f : CId) (w : Width) (op : WordOp) (thm : CId) :
    Except String Resolve := do
  unless op.isDecision do
    throw s!"word-dec: {op.leanName w} is not a word decision operation"
  let entry ← checkEqn p f thm
  match entry with
  | .eqn _ body =>
    match peelLams 2 body with
    | some (_, rhs) =>
      if (matchDecWordRhs p w op rhs).isSome then pure entry
      else throw s!"word-dec: body of {op.leanName w} does not match expected Nat.beq/ble decision form"
    | none => throw s!"word-dec: body of {op.leanName w} does not have 2 leading binders"
  | _ => throw "word-dec: checkEqn did not produce an eqn entry"

/-! ## Limb components pinned by their statement (IxMP, stage W-a)

A limb component of `WordOp` (`WordOp.limbOps`) has no constant in Lean's `Init`, so it has no
pinned address. A `word .w64 op thm` entry for one names whichever constant `f` its theorem is
about: the stored statement, which the kernel checked and whose proof `checkAxiomClosure` walks,
fixes what `f` computes on every word (every `UInt64` is `UInt64.ofNat` of a number), over the
pinned `UInt64.ofNat` tower and `Nat`'s pinned operations, as it does for a pinned operation. The
grounding reads only the statement too (`IxCCGrounding.WordCheck.wordStmtB`, whose formula for
`mulWideHi` is `IxCCGrounding.spec`; it has none for the ternary components, so it refuses their
entries). Stage W-a admits `mulWideHi`, the high word of the 128-bit product; stage W-b the four
carry components, with a word carry: carry in `c ≠ 0`, carry out `0` or `1`
(`WordOp.eval3`). -/

/-- Pinned `cond` address (`IxCC.Src.Pinned.lazyPins`, shared across 32-byte `v4.34.1`/`v4.37.1`). -/
def statementCondPin : Nat :=
  0x559de6cf0d74533ecbc4626b11c44afca490bb8093f6d73fec4ce53e4e4834e0

/-- Pinned `cond` addresses (32-byte legacy + 64-byte `B2M16` `v4.37.1`). -/
def statementCondPins : List Nat :=
  [statementCondPin,
   0xb38ec1e545ad3d9f2fd077fc9163888f1f0a79899202c6b427c3b9dd0502727492fdc6e844fe0d1d93c714894e251ba70788baf9eb31c39bda58a3bc2bcc5ad9]

/-- Pinned `Nat.log2` addresses (`v4.34.1`, `v4.37.1`, and `v4.37.1` 64-byte `B2M16` `Ixon`
addresses; untrusted lookup verified by `Log2Stored` from the recurrence equation in grounding). -/
def statementNatLog2Pins : List Nat :=
  [0x2b8efe390d0cc4f042906f261b453bf3ab520913003a3d6d0dd5b06ccd834317,
   0x9ab07a0665640537e04924cad2072e25f387788f25696cd2572303747cacf5f4,
   0xb2a4fa65954dc3f7a28557436e9af7448aa423b17c9ebfeaabde817f6f1e8d64da334be33deadc6ea0e2eaadac2519629cfa4b538ee0484f12acb188b0119388]

/-- The limb components a `word` entry names by statement (stages W-a, W-b, and W2-H.2), all at
width 64. -/
def statementWordOps : List WordOp :=
  [.mulWideHi, .addCarryLo, .addCarryOut, .subBorrowLo, .subBorrowOut, .clz64, .divWideQ, .divWideR]

/-- **The statement a `word .w64 op` entry for constant `k` must have**, `op` in
`statementWordOps`, over the program's pinned constants (the shape of `wordEqnType`'s binary
operations, with a third binder for the ternary ones), `M` the size `2^64` as a raw literal,
`xm := Nat.mod x M` and likewise `ym`, `cm`, and `cin := Nat.sub 1 (Nat.sub 1 cm)` (the carry in:
`0` for `0`, else `1`):

* `mulWideHi`: `∀ x y : Nat, k (ofNat x) (ofNat y) = ofNat (Nat.div (Nat.mul xm ym) M)`;
* `addCarryLo`: `∀ x y c : Nat, k (ofNat x) (ofNat y) (ofNat c) = ofNat (Nat.mod (Nat.add (Nat.add xm ym) cin) M)`;
* `addCarryOut`: as `addCarryLo` with `Nat.div` for `Nat.mod`;
* `subBorrowLo`: `… = ofNat (Nat.mod (Nat.sub (Nat.add M xm) (Nat.add ym cin)) M)`;
* `subBorrowOut`: `… = ofNat (Nat.sub 1 (Nat.div (Nat.sub (Nat.add M xm) (Nat.add ym cin)) M))`.

On words these are `WordOp.eval3`'s numbers. `none` for another operation or if a pinned constant is
absent. -/
def statementWordEqnType (p : Program) (op : WordOp) (k : CId) : Option Term := do
  let natC ← p.known.nat
  let eqC ← p.known.eq
  let natT : Term := .const natC []
  let ofN ← wordOpId p .w64 .ofNat
  let tyC ← pinnedId p (p.known.pins.wordTypes.lookup .w64)
  let nop := fun (o : PrimOp) (a b : Term) => do
    let c ← natOpId p o
    pure (app2 (.const c []) a b)
  let m : Term := .natLit (Width.size .w64)
  let ofNT := fun (t : Term) => app (.const ofN []) t
  let body := fun (lhs rhs : Term) => eqT eqC (.const tyC []) lhs (ofNT rhs)
  if op == .clz64 then
    let condC ← statementCondPins.findSome? fun n => pinnedId p (some n)
    let log2C ← statementNatLog2Pins.findSome? fun n => pinnedId p (some n)
    let xm ← nop .mod (.var 0) m
    let isZero ← nop .beq xm (.natLit 0)
    let sub63 ← nop .sub (.natLit 63) (app (.const log2C []) xm)
    let rhs := app (app (app (app (.const condC [.succ .zero]) natT) isZero) (.natLit 64)) sub63
    let lhs := app (.const k []) (ofNT (.var 0))
    pure (Term.pi {} natT (body lhs rhs))
  else if op == .mulWideHi then
    let xm ← nop .mod (.var 1) m
    let ym ← nop .mod (.var 0) m
    let rhs ← nop .div (← nop .mul xm ym) m
    let lhs := app2 (.const k []) (ofNT (.var 1)) (ofNT (.var 0))
    pure (Term.pi {} natT (Term.pi {} natT (body lhs rhs)))
  else if op == .divWideQ || op == .divWideR then
    let natLeC ← pinnedId p p.known.pins.natLe
    let succC ← p.known.natSucc
    let hiM0 ← nop .mod (.var 2) m
    let dM0 ← nop .mod (.var 0) m
    let bound := app2 (.const natLeC []) (app (.const succC []) hiM0) dM0
    let hiM ← nop .mod (.var 3) m
    let loM ← nop .mod (.var 2) m
    let dM ← nop .mod (.var 1) m
    let num ← nop .add (← nop .mul hiM m) loM
    let rhs ← match op with
      | .divWideQ => nop .div num dM
      | .divWideR => nop .mod num dM
      | _ => none
    let lhs := app (app (app2 (.const k []) (ofNT (.var 3)) (ofNT (.var 2))) (ofNT (.var 1))) (.var 0)
    pure (Term.pi {} natT (Term.pi {} natT (Term.pi {} natT (Term.pi {} bound (body lhs rhs)))))
  else
    let xm ← nop .mod (.var 2) m
    let ym ← nop .mod (.var 1) m
    let cm ← nop .mod (.var 0) m
    let cin ← nop .sub (.natLit 1) (← nop .sub (.natLit 1) cm)
    let sum ← nop .add (← nop .add xm ym) cin
    let dif ← nop .sub (← nop .add m xm) (← nop .add ym cin)
    let rhs ← match op with
      | .addCarryLo => nop .mod sum m
      | .addCarryOut => nop .div sum m
      | .subBorrowLo => nop .mod dif m
      | .subBorrowOut => do nop .sub (.natLit 1) (← nop .div dif m)
      | _ => none
    let lhs := app (app2 (.const k []) (ofNT (.var 2)) (ofNT (.var 1))) (ofNT (.var 0))
    pure (Term.pi {} natT (Term.pi {} natT (Term.pi {} natT (body lhs rhs))))

/-- The operation of `statementWordOps` whose statement, for constant `f`, theorem `thm` states:
how the table builder reads a `word` proposal whose subject has no pinned address. -/
def statementWordOp? (p : Program) (f thm : CId) : Option WordOp := do
  let some (.thm .safe 0 ty _) := p.decl? thm | none
  unless ty.nodesLe maxTermNodes do none
  statementWordOps.find? fun op => (statementWordEqnType p op f).any (ty.eqv ·)

/-- **Check `word .w64 op thm` for constant `f`, `op` named by statement**: `op` is in
`statementWordOps`; `f` is a safe definition without universe parameters; and `thm` passes
`checkWord`'s checks on the theorem against `statementWordEqnType` at `f`, in place of the address
condition. -/
def checkStatementWord (p : Program) (f : CId) (op : WordOp) (thm : CId) : Except String Unit := do
  unless statementWordOps.contains op do
    throw s!"word: {op.leanName .w64} is not an operation a statement names"
  let some (0, _, _) := safeDefn? p f
    | throw s!"word: the subject of {op.leanName .w64} is not a safe level-monomorphic definition"
  let some expected := statementWordEqnType p op f
    | throw s!"word: a constant the statement of {op.leanName .w64} names is absent"
  let some (.thm .safe 0 ty _) := p.decl? thm
    | throw "word: the equation is not a safe level-monomorphic theorem"
  if p.byStatement.contains thm then
    throw "word: the equation was read by its statement; its proof is not in the program"
  unless ty.nodesLe maxTermNodes do throw "word: the statement exceeds the node budget"
  unless ty.eqv expected do throw s!"word: the theorem does not state {op.leanName .w64}'s equation"
  checkAxiomClosure p thm

/-- Cached `checkStatementWord` threading a per-program `RefsCache`. -/
def checkStatementWordC (p : Program) (cache : RefsCache) (f : CId) (op : WordOp) (thm : CId) :
    Except String Unit × RefsCache :=
  if !statementWordOps.contains op then
    (.error s!"word: {op.leanName .w64} is not an operation a statement names", cache)
  else
    match safeDefn? p f with
    | some (0, _, _) =>
      match statementWordEqnType p op f with
      | none => (.error s!"word: a constant the statement of {op.leanName .w64} names is absent", cache)
      | some expected =>
        match p.decl? thm with
        | some (.thm .safe 0 ty _) =>
          if p.byStatement.contains thm then
            (.error "word: the equation was read by its statement; its proof is not in the program", cache)
          else if !ty.nodesLe maxTermNodes then
            (.error "word: the statement exceeds the node budget", cache)
          else if !ty.eqv expected then
            (.error s!"word: the theorem does not state {op.leanName .w64}'s equation", cache)
          else
            checkAxiomClosureC p cache thm
        | _ => (.error "word: the equation is not a safe level-monomorphic theorem", cache)
    | _ => (.error s!"word: the subject of {op.leanName .w64} is not a safe level-monomorphic definition", cache)

/-- Cached `checkWord` threading a per-program `RefsCache`. -/
def checkWordC (cfg : Config) (p : Program) (cache : RefsCache) (f : CId) (w : Width)
    (op : WordOp) (thm : CId) : Except String Unit × RefsCache :=
  if !cfg.words then (.error "word: fixed-width words are not enabled", cache)
  else if w == .w64 && statementWordOps.contains op then checkStatementWordC p cache f op thm
  else if !(WordOp.primitives w).contains op then
    (.error s!"word: {op.leanName w} is not a primitive operation", cache)
  else if !(some (Pinned.addrNat (p.addr f)) == p.known.pins.wordOp? w op) then
    (.error "word: the address is not the pinned one", cache)
  else
    match wordEqnType p w op with
    | none => (.error s!"word: a constant the statement of {op.leanName w} names is absent", cache)
    | some expected =>
      match p.decl? thm with
      | some (.thm .safe 0 ty _) =>
        if p.byStatement.contains thm then
          (.error "word: the equation was read by its statement; its proof is not in the program", cache)
        else if !ty.nodesLe maxTermNodes then
          (.error "word: the statement exceeds the node budget", cache)
        else if !ty.eqv expected then
          (.error s!"word: the theorem does not state {op.leanName w}'s equation", cache)
        else
          checkAxiomClosureC p cache thm
      | _ => (.error "word: the equation is not a safe level-monomorphic theorem", cache)

/-- **Check `word w op thm` for constant `f`** (the module docstring; a limb component of
`statementWordOps` at width 64 by `checkStatementWord`). -/
def checkWord (cfg : Config) (p : Program) (f : CId) (w : Width) (op : WordOp) (thm : CId) :
    Except String Unit := do
  unless cfg.words do throw "word: fixed-width words are not enabled"
  if w == .w64 && statementWordOps.contains op then return ← checkStatementWord p f op thm
  unless (WordOp.primitives w).contains op do
    throw s!"word: {op.leanName w} is not a primitive operation"
  unless some (Pinned.addrNat (p.addr f)) == p.known.pins.wordOp? w op do
    throw "word: the address is not the pinned one"
  let some expected := wordEqnType p w op
    | throw s!"word: a constant the statement of {op.leanName w} names is absent"
  let some (.thm .safe 0 ty _) := p.decl? thm
    | throw "word: the equation is not a safe level-monomorphic theorem"
  if p.byStatement.contains thm then
    throw "word: the equation was read by its statement; its proof is not in the program"
  unless ty.nodesLe maxTermNodes do throw "word: the statement exceeds the node budget"
  unless ty.eqv expected do throw s!"word: the theorem does not state {op.leanName w}'s equation"
  checkAxiomClosure p thm

/-! ## Hardware 64-bit limb primitive equations (`IxCC.Nat.LimbOps`) -/

private def app3 (f a b c : Term) : Term := app (app2 f a b) c
private def app4 (f a b c d : Term) : Term := app (app3 f a b c) d

/-- The syntactic theorem statement checked for a `LimbOp` pin against `IxCC.Nat.LimbOps`. -/
def limbEqnType (p : Program) (pins : Pinned.LimbPins) (op : LimbOp) : Option Term := do
  let natC ← p.known.nat
  let eqC ← p.known.eq
  let boolC ← p.known.bool
  let u64C ← pinnedId p (p.known.pins.wordTypes.lookup .w64)
  let ofN ← wordOpId p .w64 .ofNat
  let limbC ← pinnedId p (pins.op? op)
  let natT : Term := .const natC []
  let boolT : Term := .const boolC []
  let u64T : Term := .const u64C []
  let m : Term := .natLit (Width.size .w64)
  let nop := fun (o : PrimOp) (a b : Term) => do
    let c ← natOpId p o
    pure (app2 (.const c []) a b)
  let piNat := fun (body : Term) => Term.pi {} natT body
  let piBool := fun (body : Term) => Term.pi {} boolT body
  let of64 := fun (t : Term) => app (.const ofN []) t
  match op with
  | .clz64 =>
    let log2C ← pinnedId p pins.natLog2
    let condC ← pinnedId p pins.cond
    let xm ← nop .mod (.var 0) m
    let isZero ← nop .beq xm (.natLit 0)
    let sub63 ← nop .sub (.natLit 63) (app (.const log2C []) xm)
    let rhs := of64 (app4 (.const condC [.succ .zero]) natT isZero (.natLit 64) sub63)
    pure (piNat (eqT eqC u64T (app (.const limbC []) (of64 (.var 0))) rhs))
  | .mulWide64 =>
    let prodC ← pinnedId p pins.prodType
    let prodMkC ← pinnedId p pins.prodMk
    let pairT := app2 (.const prodC [.zero, .zero]) u64T u64T
    let xm ← nop .mod (.var 1) m
    let ym ← nop .mod (.var 0) m
    let prod ← nop .mul xm ym
    let lo := of64 (← nop .mod prod m)
    let hi := of64 (← nop .div prod m)
    let lhs := app2 (.const limbC []) (of64 (.var 1)) (of64 (.var 0))
    let rhs := app4 (.const prodMkC [.zero, .zero]) u64T u64T lo hi
    pure (piNat (piNat (eqT eqC pairT lhs rhs)))
  | .divWide64 =>
    let prodC ← pinnedId p pins.prodType
    let prodMkC ← pinnedId p pins.prodMk
    let natLeC ← pinnedId p p.known.pins.natLe
    let succC ← p.known.natSucc
    let pairT := app2 (.const prodC [.zero, .zero]) u64T u64T
    -- Bound variables under `∀ hi lo d : Nat, ∀ h : Nat.le (Nat.succ (hi % 2^64)) (d % 2^64), ...`:
    -- In `h`'s type (depth 3): hi = var 2, lo = var 1, d = var 0
    -- In body (depth 4): hi = var 3, lo = var 2, d = var 1, h = var 0
    let hiM0 ← nop .mod (.var 2) m
    let dM0 ← nop .mod (.var 0) m
    let bound := app2 (.const natLeC []) (app (.const succC []) hiM0) dM0
    let hiM ← nop .mod (.var 3) m
    let loM ← nop .mod (.var 2) m
    let dM ← nop .mod (.var 1) m
    let num ← nop .add (← nop .mul hiM m) loM
    let q := of64 (← nop .div num dM)
    let r := of64 (← nop .mod num dM)
    let lhs := app4 (.const limbC []) (of64 (.var 3)) (of64 (.var 2)) (of64 (.var 1)) (.var 0)
    let rhs := app4 (.const prodMkC [.zero, .zero]) u64T u64T q r
    pure (piNat (piNat (piNat (.pi {} bound (eqT eqC pairT lhs rhs)))))
  | .addCarry64 =>
    let prodC ← pinnedId p pins.prodType
    let prodMkC ← pinnedId p pins.prodMk
    let b2nC ← pinnedId p pins.boolToNat
    let pairT := app2 (.const prodC [.zero, .zero]) u64T boolT
    let xm ← nop .mod (.var 2) m
    let ym ← nop .mod (.var 1) m
    let cn := app (.const b2nC []) (.var 0)
    let sum ← nop .add (← nop .add xm ym) cn
    let carry ← nop .ble m sum
    let lhs := app3 (.const limbC []) (of64 (.var 2)) (of64 (.var 1)) (.var 0)
    let rhs := app4 (.const prodMkC [.zero, .zero]) u64T boolT (of64 sum) carry
    pure (piNat (piNat (piBool (eqT eqC pairT lhs rhs))))
  | .subBorrow64 =>
    let prodC ← pinnedId p pins.prodType
    let prodMkC ← pinnedId p pins.prodMk
    let b2nC ← pinnedId p pins.boolToNat
    let condC ← pinnedId p pins.cond
    let succC ← p.known.natSucc
    let pairT := app2 (.const prodC [.zero, .zero]) u64T boolT
    let xm ← nop .mod (.var 2) m
    let ym ← nop .mod (.var 1) m
    let bn := app (.const b2nC []) (.var 0)
    let sub ← nop .add ym bn
    let borrow ← nop .ble (app (.const succC []) xm) sub
    let hiDiff ← nop .sub (← nop .add m xm) sub
    let loDiff ← nop .sub xm sub
    let diff := app4 (.const condC [.succ .zero]) natT borrow hiDiff loDiff
    let lhs := app3 (.const limbC []) (of64 (.var 2)) (of64 (.var 1)) (.var 0)
    let rhs := app4 (.const prodMkC [.zero, .zero]) u64T boolT (of64 diff) borrow
    pure (piNat (piNat (piBool (eqT eqC pairT lhs rhs))))

/-- Check a hardware 64-bit limb primitive's pinned equation theorem (mirroring `checkWord`). -/
def checkLimb (cfg : Config) (p : Program) (pins : Pinned.LimbPins) (f : CId) (op : LimbOp)
    (thm : CId) : Except String Unit := do
  unless cfg.words do throw "limb: fixed-width words are not enabled"
  unless some (Pinned.addrNat (p.addr f)) == pins.op? op do
    throw s!"limb: {op.leanName} address is not the pinned one"
  let some expected := limbEqnType p pins op
    | throw s!"limb: a constant the statement of {op.leanName} names is absent"
  let some (.thm .safe 0 ty _) := p.decl? thm
    | throw "limb: the equation is not a safe level-monomorphic theorem"
  if p.byStatement.contains thm then
    throw "limb: the equation was read by its statement; its proof is not in the program"
  unless ty.nodesLe maxTermNodes do throw "limb: the statement exceeds the node budget"
  unless ty.eqv expected do throw s!"limb: the theorem does not state {op.leanName}'s equation"
  checkAxiomClosure p thm

/-- Cached `checkLimb` threading a per-program `RefsCache`. -/
def checkLimbC (cfg : Config) (p : Program) (cache : RefsCache) (pins : Pinned.LimbPins)
    (f : CId) (op : LimbOp) (thm : CId) : Except String Unit × RefsCache :=
  if !cfg.words then (.error "limb: fixed-width words are not enabled", cache)
  else if !(some (Pinned.addrNat (p.addr f)) == pins.op? op) then
    (.error s!"limb: {op.leanName} address is not the pinned one", cache)
  else
    match limbEqnType p pins op with
    | none => (.error s!"limb: a constant the statement of {op.leanName} names is absent", cache)
    | some expected =>
      match p.decl? thm with
      | some (.thm .safe 0 ty _) =>
        if p.byStatement.contains thm then
          (.error "limb: the equation was read by its statement; its proof is not in the program", cache)
        else if !ty.nodesLe maxTermNodes then
          (.error "limb: the statement exceeds the node budget", cache)
        else if !ty.eqv expected then
          (.error s!"limb: the theorem does not state {op.leanName}'s equation", cache)
        else
          checkAxiomClosureC p cache thm
      | _ => (.error "limb: the equation is not a safe level-monomorphic theorem", cache)

end IxCC.Src.Table
