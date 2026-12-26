import IxCC.Shape.Basic
import IxCC.Src.Semantics
import IxCC.Src.Proof.NatMap

/-!
# Executable core of the source shape decision (`IxCC.Shape.Src.CheckCore`)

Executable definitions for `IxCC.Shape.Src.Check` (certificate lookup, term synthesis `synth`,
indexed lookup `synthL` / `entryOkL`, per-entry check `entryOk`, whole-certificate check `certOk`,
and the shared signature/word-argument vocabulary `DataDecl`, `Sig`, `wordArgs`, `wordArgsT`,
`wordResOk`, `srcShape`), separated from the progress judgment and soundness proofs
(`IxCC.Shape.Src.Judgment`, `IxCC.Shape.Src.Check`) so production binaries (`ixcc`) do not import
proof modules.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Shape (Shape arrows)

/-! ## Vocabulary shared with the judgment -/

/-- **One instance of a data type** (the vocabulary's `DataDecl` at source constants): its
inductive, the shapes of its parameter slots, each constructor with the shapes of all its
fields, in index order, whether E6 may project it, and the levels its values carry. -/
abbrev DataDecl := IxCC.Shape.DataDecl CId

/-- A signature: the shapes each constant has at each instantiation of its levels
(several, where it is used at several), and the constructors of each enumeration in
index order. -/
structure Sig where
  inst : CId → Levels → Shape → Prop
  enums : CId → Option (List CId)
  datas : Nat → Option DataDecl
  /-- the data entry of each width's tower, where words of the width are used -/
  words : Width → Option Nat := fun _ => none
  /-- the entry of `String`, of which a string literal's constructor form (E9) is a value -/
  str : Option Nat := none
  /-- `arrList s e = some d`: field 0 of the structure `s` read from an array of elements of shape
  `e` is a value of entry `d` (`HasShape.projArr`) -/
  arrList : CId → Shape → Option Nat := fun _ _ => none

/-- **The operand shapes and the result shape of a word operation**, for the operations of
W1 that F6w computes: one or two word operands (`ofNat`'s a `Nat`), a word or a `Nat`
result. The decisions are not primitives in W1 (`WordResult.dec` is stuck) and the limb
operations are not user code; neither is in the fragment. -/
def wordArgs (w : Width) : WordOp → Option (List Shape × Shape)
  | .ofNat => some ([.nat], .word w)
  | .toNat => some ([.word w], .nat)
  | .convert w' => some ([.word w], .word w')
  | .complement => some ([.word w], .word w)
  | .neg => some ([.word w], .word w)
  | .add => some ([.word w, .word w], .word w)
  | .sub => some ([.word w, .word w], .word w)
  | .mul => some ([.word w, .word w], .word w)
  | .div => some ([.word w, .word w], .word w)
  | .mod => some ([.word w, .word w], .word w)
  | .land => some ([.word w, .word w], .word w)
  | .lor => some ([.word w, .word w], .word w)
  | .xor => some ([.word w, .word w], .word w)
  | .shiftLeft => some ([.word w, .word w], .word w)
  | .shiftRight => some ([.word w, .word w], .word w)
  | _ => none

/-- **The operand and result shapes of a word operation**, `wordArgs` and the limb components:
`clz64`, `mulWideLo`, `mulWideHi` (binary) and the carry and borrow components (ternary). F6w never
sticks on them (`wordValueT_ok`). Not the decisions (not primitives in W1) and not `divWideQ`,
`divWideR` (stuck when the high word is not below the divisor). -/
def wordArgsT (w : Width) : WordOp → Option (List Shape × Shape)
  | .ofNat => some ([.nat], .word w)
  | .toNat => some ([.word w], .nat)
  | .convert w' => some ([.word w], .word w')
  | .complement | .neg | .clz64 => some ([.word w], .word w)
  | .add | .sub | .mul | .div | .mod | .land | .lor | .xor | .shiftLeft | .shiftRight
  | .mulWideLo | .mulWideHi => some ([.word w, .word w], .word w)
  | .addCarryLo | .addCarryOut | .subBorrowLo | .subBorrowOut =>
    some ([.word w, .word w, .word w], .word w)
  | .decEq | .decLt | .decLe | .divWideQ | .divWideR => none

/-- A word result names its width's entry. -/
def wordResOk (sig : Sig) : Shape → Bool
  | .word w => (sig.words w).isSome
  | _ => true

/-- The shape of a field F3 hands a rule: an index slot's, or irrelevant. -/
def srcShape (idx : List Shape) : FieldSrc → Shape
  | .index i => idx.getD i .irr
  | .proof => .irr

/-! ## Certificate and signature -/

/-- The certificate (the vocabulary's `SrcCert`): the instances, each enumeration's
constructors in index order, the data entries, the `let` shapes, the word entries. -/
abbrev Cert := IxCC.Shape.SrcCert

/-- The constructors a certificate lists for an enumeration: its first entry's. -/
def lookupEnum : List (CId × List CId) → CId → Option (List CId)
  | [], _ => none
  | (I', cs) :: l, I => if I = I' then some cs else lookupEnum l I

/-- The entry of the first array list for structure `s` at element shape `e`. -/
def arrListOf (arrs : List (CId × Shape × Nat)) (s : CId) (e : Shape) : Option Nat :=
  (arrs.find? fun a => a.1 == s && decide (a.2.1 = e)).map (·.2.2)

/-- The signature a certificate states. -/
def Cert.sig (cert : Cert) : Sig where
  inst c ls σ := (c, ls, σ) ∈ cert.insts
  enums := lookupEnum cert.enums
  datas d := cert.datas[d]?
  words w := (cert.words.lookup w).map (·.1)
  str := cert.str
  arrList := arrListOf cert.arrLists

/-- **A width's tower entries** `(w, d, dB, dF)`: `UIntN.ofBitVec` the one constructor of
entry `d`, with no parameter and a field of entry `dB`; `BitVec.ofFin` that of `dB`, one
parameter, a field of `dF`; `Fin.mk` that of `dF`, one parameter, fields `nat` and `irr`;
none at universe levels. Then the tower F6w builds is a value of `d` (`wordEntryOk_sound`). -/
def wordEntryOk (p : Program) (cert : Cert) (e : Width × Nat × Nat × Nat) : Bool :=
  match p.wordCtor? e.1, p.known.bitVecOfFin, p.known.finMk, cert.datas[e.2.1]?,
      cert.datas[e.2.2.1]?, cert.datas[e.2.2.2]? with
  | some c, some bv, some fin, some D, some DB, some DF =>
    decide (D.ctors = [(c, [.data e.2.2.1])]) && decide (D.params.length = 0) &&
      decide (D.ls = []) && decide (DB.ctors = [(bv, [.data e.2.2.2])]) &&
      decide (DB.params.length = 1) && decide (DB.ls = []) &&
      decide (DF.ctors = [(fin, [.natLt e.1.size, .irr])]) && decide (DF.params.length = 1) &&
      decide (DF.ls = [])
  | _, _, _, _, _, _ => false

/-! ## The `String` entry (E9) -/

/-- The entries a `String` entry's chain names, read off the certificate (unproved; the check
compares them): its byte array's entry and, where that is a data entry, the `Array`'s and the
`List`'s. -/
def strIdx (cert : Cert) (d : Nat) : Nat × Nat × Nat :=
  let dB := match cert.datas[d]? with
    | some D => match D.ctors with
      | [(_, .data dB :: _)] => dB
      | _ => 0
    | none => 0
  let dA := match cert.datas[dB]? with
    | some B => match B.ctors with
      | [(_, [.data dA])] => dA
      | _ => 0
    | none => 0
  let dL := match cert.datas[dA]? with
    | some A => match A.ctors with
      | [(_, [.data dL])] => dL
      | _ => 0
    | none => 0
  (dB, dA, dL)

/-- **A `String` entry over a `List` of bytes** `(d, dB, dA, dL)`: the pinned
`String.ofByteArray` the one constructor of entry `d`, with no parameter and fields of entry `dB`
and `irr`; `ByteArray.mk` that of `dB`, no parameter, a field of `dA`; `Array.mk` that of `dA`
at universe `0`, one parameter, a field of `dL`; `dL` the `List` of `UInt8` words at universe
`0`; the pins E9 reads present and the width of `UInt8` with entries. Then a string literal's
constructor form is a value of `d` (`strEntryAt_sound`). -/
def strEntryAt (p : Program) (cert : Cert) (d dB dA dL : Nat) : Bool :=
  match p.known.stringOfByteArray, p.known.byteArrayMk, p.known.uint8, p.known.arrayMk,
      p.known.listNil, p.known.listCons, cert.datas[d]?, cert.datas[dB]?, cert.datas[dA]?,
      cert.datas[dL]? with
  | some cs, some cb, some _, some am, some nil, some cons, some D, some B, some A, some L =>
    decide (D.ctors = [(cs, [.data dB, .irr])]) && decide (D.params.length = 0) &&
      decide (D.ls = []) && decide (B.ctors = [(cb, [.data dA])]) &&
      decide (B.params.length = 0) && decide (B.ls = []) &&
      decide (A.ctors = [(am, [.data dL])]) && decide (A.params.length = 1) &&
      decide (A.ls = [0]) && decide (L.ctors = [(nil, []), (cons, [.word .w8, .data dL])]) &&
      decide (L.params.length = 1) && decide (L.ls = [0]) && (cert.words.lookup .w8).isSome
  | _, _, _, _, _, _, _, _, _, _ => false

/-- **The certificate's `String` entry**, where it names one, is a `String` entry over a `List`
of bytes. -/
def strEntryOk (p : Program) (cert : Cert) : Bool :=
  match cert.str with
  | some d => strEntryAt p cert d (strIdx cert d).1 (strIdx cert d).2.1 (strIdx cert d).2.2
  | none => true

/-- F6w at a word operation: the instance is its operand and result shapes, and a word
result's width has entries. -/
def wordOk (cert : Cert) (w : Width) (op : WordOp) (σ : Shape) : Bool :=
  match wordArgs w op with
  | some (σs, τ) => decide (σ = arrows σs τ) && wordResOk cert.sig τ
  | none => false

/-- The shapes the certificate lists for a constant at given levels. -/
def instsOf : List (CId × Levels × Shape) → CId → Levels → List Shape
  | [], _, _ => []
  | (c', ls', σ) :: l, c, ls =>
    if c' = c ∧ ls' = ls then σ :: instsOf l c ls else instsOf l c ls

/-! ## Shape synthesis -/

/-- What an application returns, per shape of the function: at an irrelevant argument
the domain must be `irr`; at a relevant one the argument must check against it. -/
def appRes (irrArg : Bool) (argOk : Shape → Bool) : Shape → List Shape
  | .fn σ τ => if irrArg then (if σ = .irr then [τ] else []) else (if argOk σ then [τ] else [])
  | _ => []

/-- What a projection returns, per shape of its subject: field `i` of a structure's
entry of the projected inductive. -/
def projRes (datas : List DataDecl) (s : CId) (i : Nat) : Shape → List Shape
  | .data d =>
    match datas[d]? with
    | some D =>
      if D.struct = true ∧ D.ind = s then
        match D.ctors with
        | [e] => (e.2[i]?).toList
        | _ => []
      else []
    | none => []
  | _ => []

/-- What is known of the shape of a term being synthesized: nothing, all of it, or
(for a λ or multi-argument λ beta-redex in function position) its domain and the
expectation for its body. -/
inductive Exp where
  | none
  | full (σ : Shape)
  | dom (σ : Shape) (rest : Exp)
  /-- the term is the function of an application spine with `n + 1` arguments still to
  come, whose result is expected to be `ρ` (read only to prune a head's candidates) -/
  | after (n : Nat) (ρ : Shape)

/-- A shape and, at an intersection, its parts. -/
def parts : Shape → List Shape
  | .inter a b => .inter a b :: (parts a ++ parts b)
  | .natLt b => [.natLt b, .nat]
  | σ => [σ]

/-- Is the term a λ? -/
def isLam : Term → Bool
  | .lam _ _ _ => true
  | _ => false

/-- Is the term a λ or a multi-argument application spine headed by a λ (a beta-redex)? -/
def isBetaLam : Term → Bool
  | .lam _ _ _ => true
  | .app f _ _ _ => isBetaLam f
  | _ => false

/-- **Checking a term against a shape**, from its synthesis `f`: at an intersection,
against both parts; at `any`, a λ (nothing to check) or a term with some shape;
otherwise the shape is among those synthesized when it is expected. -/
def chkWith (f : Exp → List Shape) (lam : Bool) : Shape → Bool
  | .inter a b => chkWith f lam a && chkWith f lam b
  | .any => lam || !(f .none).isEmpty
  | .nat => decide (Shape.nat ∈ f (.full .nat))
  | .enum I => decide (Shape.enum I ∈ f (.full (.enum I)))
  | .data d => decide (Shape.data d ∈ f (.full (.data d)))
  | .irr => decide (Shape.irr ∈ f (.full .irr))
  | .fn σ τ => decide (Shape.fn σ τ ∈ f (.full (.fn σ τ)))
  | .word w => decide (Shape.word w ∈ f (.full (.word w)))
  | .natLt b => (f (.full (.natLt b))).any fun σ =>
      match σ with
      | .natLt a => decide (a ≤ b)
      | _ => false
  | .arr e n => decide (Shape.arr e n ∈ f (.full (.arr e n)))

/-- Remove duplicates from a list of shapes, preserving membership subset. -/
def dedupShapes : List Shape → List Shape
  | [] => []
  | a :: as =>
    let r := dedupShapes as
    if r.contains a then r else a :: r

/-- Whether a term contains a `let`-bound lambda (`let jp := fun ...`). When the value `v` of
an outer `let x := v; body` itself contains nested `let`-bound lambdas (e.g., Lean's `do`/`match`
join-point chains), checking `body` before `v` filters `lets` to the unique shape `body` uses,
avoiding `|lets|^depth` exponential blowup. -/
def hasLetLam : Term → Bool
  | .letE _ _ _ _ v b => isLam v || hasLetLam v || hasLetLam b
  | .lam _ _ b => hasLetLam b
  | .app f a _ _ => hasLetLam f || hasLetLam a
  | .proj _ _ e => hasLetLam e
  | _ => false

/-- Deduplicate and drop shapes already subsumed by another entry via `parts`
(e.g. `.nat` when `.natLt b` is present), avoiding exponential branching on `let`-chains. -/
def letShapes (xs : List Shape) : List Shape :=
  let u := dedupShapes xs
  u.filter fun σ => !(u.any fun τ => τ != σ && (parts τ).contains σ)

/-- Does synthesis of the term read what is expected of it? A λ, `let`, application spine,
or literal reads its expectation (for applications, `wants` prunes the head's candidates
before checking arguments, avoiding exponential blowup on nested `ite`/`Bind.bind` chains). -/
def readsExp : Term → Bool
  | .lam _ _ _ => true
  | .letE _ _ _ _ _ _ => true
  | .app _ _ _ _ => true
  | .natLit _ => true
  | _ => false

/-- Is a candidate shape of a function worth an argument check, given what is expected of
the application? With the whole shape `ρ` expected, every consumer of the result only
asks whether `ρ` is among it (`chkWith`, `rulesOk`), so a candidate `σ → τ` with `ρ` not
among `τ`'s parts is dropped before its argument is checked. Soundness is untouched (the
result only shrinks). -/
def wants : Exp → Shape → Bool
  | .full ρ, .fn _ τ => reach 0 ρ τ
  | .after n ρ, .fn _ τ => reach (n + 1) ρ τ
  | .full _, _ => false
  | .after _ _, _ => false
  | _, _ => true
where
  /-- `τ`, applied to `n` more arguments (through the parts each application keeps), can
  have `ρ` among its parts -/
  reach : Nat → Shape → Shape → Bool
    | 0, ρ, τ => decide (ρ ∈ parts τ)
    | n + 1, ρ, τ => (parts τ).any fun τ' =>
      match τ' with
      | .fn _ τ'' => reach n ρ τ''
      | _ => false

/-- What the function of an application is expected to be, from what the application is:
a spine's expected result travels to its head, so the head's candidates are pruned before
any argument is checked (a λ argument in the middle of a spine is then checked against
the one candidate that can give the result, not against every instance of the head). -/
def fnExp : Exp → Exp
  | .full ρ => .after 0 ρ
  | .after n ρ => .after (n + 1) ρ
  | _ => .none

/-- **One application step of `synth`**: the function's candidates `fs`, pruned by the
expectation `e`, each applied to the argument. `asN` is the argument's synthesis at no
expectation, used for every candidate when the argument does not read its expectation;
`full` re-synthesizes it at an expectation (a λ). A function of its own, so that `asN`
is an argument evaluated once before the call, never a binding moved into the closure
that runs once per candidate. -/
@[noinline] def appStep (irrArg readsE lamA : Bool) (full : Exp → List Shape)
    (asN : List Shape) (e : Exp) (fs : List Shape) : List Shape :=
  dedupShapes (((dedupShapes (fs.filter (wants e))).flatMap fun s =>
    appRes irrArg (fun σ => if readsE then chkWith full lamA σ else chkWith (fun _ => asN) false σ)
      s).flatMap parts)

/-- **Shape synthesis at levels `ls`**: the shapes of a term in a context, an
intersection with its parts. Only a λ reads what is expected: the whole shape (a λ
passed as an argument, a body checked against an instance), or the domain (a λ applied
on the spot: the domain is the argument's shape). An argument and a body are checked
against the shape they must have (`chkWith`). -/
def synth (insts : List (CId × Levels × Shape)) (datas : List DataDecl) (lets : List Shape)
    (str : Option Nat) (ls : Levels) :
    List Shape → Term → Exp → List Shape
  | Γ, .var i, _ => ((Γ[i]?).toList).flatMap parts
  | _, .natLit n, e =>
    .nat :: (match e with
      | .full (.natLt b) => if n < b then [.natLt b] else []
      | _ => [])
  | _, .strLit _, _ => .any :: str.toList.map .data
  | _, .sort _, _ => [.irr]
  | _, .pi _ _ _, _ => [.irr]
  | _, .const c us, _ => (instsOf insts c (us.map (evalUniv ls))).flatMap parts
  | Γ, .app f a _ r, e =>
    let irr := r.irrAt ls
    let re := readsExp a
    let beta := isBetaLam f
    let asN := if irr || (re && !beta) then [] else synth insts datas lets str ls Γ a .none
    appStep irr re (isLam a) (fun e => synth insts datas lets str ls Γ a e) asN e
      (if beta then
        (if irr then [Shape.irr] else asN).flatMap fun σ =>
          synth insts datas lets str ls Γ f (.dom σ e)
      else synth insts datas lets str ls Γ f (fnExp e))
  | Γ, .lam b _ body, e =>
    match e with
    | .full (.fn σ τ) =>
      if b.propWhen.allowsBeta ls then
        if chkWith (fun e => synth insts datas lets str ls (σ :: Γ) body e) (isLam body) τ then [.fn σ τ]
        else []
      else []
    | .dom σ rest =>
      if b.propWhen.allowsBeta ls then
        (synth insts datas lets str ls (σ :: Γ) body rest).map fun τ => .fn σ τ
      else []
    | _ => []
  | Γ, .letE _ _ r _ v body, e =>
    if r.irrAt ls then synth insts datas lets str ls (.irr :: Γ) body e
    else
      let direct := (letShapes (synth insts datas lets str ls Γ v .none)).flatMap fun σ =>
        synth insts datas lets str ls (σ :: Γ) body e
      let fromLets := if isLam v then
          if hasLetLam v then
            lets.flatMap fun σ =>
              let bs := synth insts datas lets str ls (σ :: Γ) body e
              if bs.isEmpty then []
              else if chkWith (fun e => synth insts datas lets str ls Γ v e) true σ then bs
              else []
          else
            (letShapes (lets.filter fun σ =>
              chkWith (fun e => synth insts datas lets str ls Γ v e) true σ)).flatMap fun σ =>
              synth insts datas lets str ls (σ :: Γ) body e
        else []
      dedupShapes (direct ++ fromLets)
  | Γ, .proj s i e', _ =>
    dedupShapes (((synth insts datas lets str ls Γ e' .none).flatMap fun σ => projRes datas s i σ).flatMap parts)

/-! ## Reading a shape apart (unproved helpers; the checks compare afterwards) -/

/-- The `n`-th argument shape, or `irr`. -/
def argAt : Nat → Shape → Shape
  | 0, .fn a _ => a
  | n + 1, .fn _ b => argAt n b
  | _, _ => .irr

/-- What is left after `n` arrows. -/
def resAfter : Nat → Shape → Shape
  | n + 1, .fn _ b => resAfter n b
  | _, τ => τ

/-- The first `n` argument shapes. -/
def argsUpTo : Nat → Shape → List Shape
  | n + 1, .fn a b => a :: argsUpTo n b
  | _, _ => []

/-! ## Special heads -/

/-- The parameter count and the field shapes of the constructors of what a recursor of
`ind` scrutinises at shape `σ`. -/
def fldsOf (p : Program) (cert : Cert) (ind : CId) : Shape → Option (Nat × List (List Shape))
  | .nat => if (some ind == p.known.nat) then some (0, [[], [.nat]]) else none
  | .enum I =>
    if I = ind then (lookupEnum cert.enums I).map fun cs => (0, cs.map fun _ => []) else none
  | .data d =>
    match cert.datas[d]? with
    | some D => if D.ind = ind then some (D.params.length, D.ctors.map fun e => e.2) else none
    | none => none
  | .word w =>
    match cert.words.lookup w with
    | some e =>
      match cert.datas[e.1]? with
      | some D => if D.ind = ind then some (D.params.length, D.ctors.map fun e => e.2) else none
      | none => none
    | none => none
  | _ => none

def isOrdinary : Option RecKind → Bool
  | some .ordinary => true
  | _ => false

/-- A `Bool`-valued primitive: its result is an enumeration of the certificate that
lists both pinned `Bool` constructors. -/
def predOk (p : Program) (cert : Cert) (op : PrimOp) (σ : Shape) : Bool :=
  cert.enums.any fun e =>
    decide (lookupEnum cert.enums e.1 = some e.2) &&
      decide (σ = arrows (List.replicate op.arity .nat) (.enum e.1)) &&
      decide (p.known.boolTrue ∈ e.2.map some) && decide (p.known.boolFalse ∈ e.2.map some)

/-- A `case` entry at an instance `params → irr → σ₁ → minors → τ`. -/
def casesOk (p : Program) (cert : Cert) (σ : Shape) (ind : CId) (np nmin ni : Nat) : Bool :=
  match fldsOf p cert ind (argAt (np + 1) σ) with
  | some (np', flds) =>
    decide (np' = (argsUpTo np σ).length) && decide ((argsUpTo np σ).length = np) &&
      decide (ni = 0) && decide (nmin = flds.length) &&
      decide (σ = arrows (argsUpTo np σ ++ (.irr :: argAt (np + 1) σ :: flds.map fun fl =>
        arrows fl (resAfter (np + 2 + flds.length) σ))) (resAfter (np + 2 + flds.length) σ))
  | none => false

/-- A `case` entry over a subsingleton recursor at
`params → irr → indices → major → minor → τ`, the pieces given. -/
def casesSubOkAt (σ : Shape) (np nmin ni : Nat) (srcs : List FieldSrc) (ps idx : List Shape)
    (maj τ : Shape) : Bool :=
  decide (ps.length = np) && decide (idx.length = ni) && decide (nmin = 1) &&
    (srcs.all fun x =>
      match x with
      | .index i => decide (i < idx.length)
      | .proof => true) &&
    decide (σ = arrows (ps ++ (.irr :: (idx ++ [maj, arrows (srcs.map (srcShape idx)) τ]))) τ)

/-- A `case` entry over a subsingleton recursor, at an instance. -/
def casesSubOk (σ : Shape) (np nmin ni : Nat) (srcs : List FieldSrc) : Bool :=
  casesSubOkAt σ np nmin ni srcs (argsUpTo np σ) (argsUpTo ni (resAfter (np + 1) σ))
    (argAt (np + 1 + ni) σ) (resAfter (np + 1 + ni + 2) σ)

/-- Each rule of a recursor peels its λs and its body has the result shape in the
environment F2 builds (`pre`: the parameters, the motive and the minors; then the
fields), from rule `j` on. -/
def rulesOk (insts : List (CId × Levels × Shape)) (datas : List DataDecl) (lets : List Shape)
    (str : Option Nat) (ls : Levels)
    (rules : List Rule)
    (pre : List Shape) (τ : Shape) : Nat → List (List Shape) → Bool
  | _, [] => true
  | j, fl :: rest =>
    (match rules[j]? with
      | some rule =>
        match peelLams (pre.length + fl.length) rule.rhs with
        | some body =>
          decide (τ ∈ synth insts datas lets str ls (fl.reverse ++ pre.reverse) body (.full τ))
        | none => false
      | none => false) && rulesOk insts datas lets str ls rules pre τ (j + 1) rest

/-- An ordinary recursor at `params → irr → minors → major → τ`, the pieces given. -/
def recrOkAt (p : Program) (cert : Cert) (ls : Levels) (σ : Shape) (ind : CId)
    (np nmot nmin ni : Nat) (rules : List Rule) (ps ms : List Shape) (maj τ : Shape) : Bool :=
  match fldsOf p cert ind maj with
  | some (np', flds) =>
    decide (np' = np) && decide (nmot = 1) && decide (ni = 0) && decide (ps.length = np) &&
      decide (ms.length = nmin) && decide (σ = arrows ((ps ++ .irr :: ms) ++ [maj]) τ) &&
      rulesOk cert.insts cert.datas cert.lets cert.str ls rules (ps ++ .irr :: ms) τ 0 flds
  | none => false

/-- An ordinary recursor at an instance `params → irr → minors → major → τ`. -/
def recrOk (p : Program) (cert : Cert) (ls : Levels) (σ : Shape) (ind : CId)
    (np nmot nmin ni : Nat) (rules : List Rule) : Bool :=
  recrOkAt p cert ls σ ind np nmot nmin ni rules (argsUpTo np σ)
    (argsUpTo nmin (resAfter (np + 1) σ)) (argAt (np + 1 + nmin) σ) (resAfter (np + 2 + nmin) σ)

/-- A subsingleton recursor at `pre → indices → major → τ`, the pieces given: rule 0's
body has the result shape on `pre` and the fields F3 takes from the index slots. -/
def recrSubOkAt (cert : Cert) (ls : Levels) (σ : Shape) (np nmot nmin ni : Nat)
    (rules : List Rule) (srcs : List FieldSrc) (pre idx : List Shape) (maj τ : Shape) : Bool :=
  decide (pre.length = np + nmot + nmin) && decide (idx.length = ni) &&
    decide (σ = arrows (pre ++ (idx ++ [maj])) τ) &&
    match rules[0]? with
    | some rule =>
      match peelLams (pre.length + srcs.length) rule.rhs with
      | some body =>
        chkWith (fun e => synth cert.insts cert.datas cert.lets cert.str ls
          ((srcs.map (srcShape idx)).reverse ++ pre.reverse) body e) (isLam body) τ
      | none => false
    | none => false

/-- A subsingleton recursor at an instance. -/
def recrSubOk (cert : Cert) (ls : Levels) (σ : Shape) (np nmot nmin ni : Nat)
    (rules : List Rule) (srcs : List FieldSrc) : Bool :=
  recrSubOkAt cert ls σ np nmot nmin ni rules srcs (argsUpTo (np + nmot + nmin) σ)
    (argsUpTo ni (resAfter (np + nmot + nmin) σ)) (argAt (np + nmot + nmin + ni) σ)
    (resAfter (np + nmot + nmin + ni + 1) σ)

/-! ## Constructors -/

def zeroOk (p : Program) (c : CId) (np nf : Nat) (σ : Shape) : Bool :=
  decide (np = 0) && decide (nf = 0) && (some c == p.known.natZero) && decide (σ = .nat)

def succOk (p : Program) (c : CId) (np nf : Nat) (σ : Shape) : Bool :=
  decide (np = 0) && decide (nf = 1) && (some c == p.known.natSucc) &&
    !(some c == p.known.natZero) && decide (σ = .fn .nat .nat)

def enumCtorOk (cert : Cert) (c : CId) (σ : Shape) : Bool :=
  cert.enums.any fun e =>
    decide (lookupEnum cert.enums e.1 = some e.2) && decide (c ∈ e.2) && decide (σ = .enum e.1)

/-- Constructor `c` of entry `D`, numbered `d`, at the instance `params → fields → data d`. -/
def dataCtorAt (c : CId) (ls : Levels) (σ : Shape) (d : Nat) (D : DataDecl) : Bool :=
  D.ctors.any fun e =>
    decide (e.1 = c) && decide ((argsUpTo D.params.length σ).length = D.params.length) &&
      decide (ls = D.ls) && decide (σ = arrows (argsUpTo D.params.length σ ++ e.2) (.data d))

/-- The entries from number `d` on, in one pass (an indexed scan would read the list
quadratically: `cert.datas[d]?` is linear in `d`, and a program with polymorphic
recursion has as many entries as instances). -/
def dataCtorScan (c : CId) (ls : Levels) (σ : Shape) : Nat → List DataDecl → Bool
  | _, [] => false
  | d, D :: rest => dataCtorAt c ls σ d D || dataCtorScan c ls σ (d + 1) rest

/-- A constructor whose value nobody inspects: the instance `params → fields → any`, at a
constructor that is not one of `Nat`'s. -/
def ctorAnyOk (p : Program) (c : CId) (np nf : Nat) (σ : Shape) : Bool :=
  !(some c == p.known.natZero) && !(some c == p.known.natSucc) &&
    decide ((argsUpTo (np + nf) σ).length = np + nf) &&
    decide (σ = arrows (argsUpTo (np + nf) σ) .any)

/-- A constructor of a data entry, at the instance `params → fields → data d`. -/
def dataCtorOk (cert : Cert) (c : CId) (ls : Levels) (σ : Shape) : Bool :=
  dataCtorScan c ls σ 0 cert.datas

/-- The argument shapes of `σ₁ → … → σₙ → τ`, `τ` not a function. -/
def argsAll : Shape → List Shape
  | .fn a b => a :: argsAll b
  | _ => []

/-- **The tower constructor of a width at the width's entry**, at the instance
`params → fields → word w`: the same instance with `data d` for `word w` is one of the
entry's constructors (`dataCtorAt`). -/
def wordCtorOk (cert : Cert) (c : CId) (ls : Levels) (σ : Shape) : Bool :=
  cert.words.any fun e =>
    decide (cert.words.lookup e.1 = some e.2) && decide (σ = arrows (argsAll σ) (.word e.1)) &&
      match cert.datas[e.2.1]? with
      | some D => dataCtorAt c ls (arrows (argsAll σ) (.data e.2.1)) e.2.1 D
      | none => false

/-- A data entry's constructors are constructors of its inductive, from index `j`
on, with the entry's parameter count and their own field counts. -/
def ctorsOk (p : Program) (D : DataDecl) : Nat → List (CId × List Shape) → Bool
  | _, [] => true
  | j, e :: rest =>
    (match p.decl? e.1 with
      | some (.ctor _ _ ind cidx np nf _) =>
        decide (ind = D.ind) && decide (cidx = j) && decide (np = D.params.length) &&
          decide (nf = e.2.length) && !(some e.1 == p.known.natZero) &&
          !(some e.1 == p.known.natSucc)
      | _ => false) && ctorsOk p D (j + 1) rest

/-- An entry E6 may project is of an inductive with exactly its one constructor. -/
def structOk (p : Program) (D : DataDecl) : Bool :=
  !D.struct ||
    (match D.ctors, p.decl? D.ind with
      | [e], some (.induct _ _ _ _ _ [c']) => decide (c' = e.1)
      | _, _ => false)

/-- An enumeration's listed constructors are its constructors, from index `i` on. -/
def enumOk (p : Program) (I : CId) : Nat → List CId → Bool
  | _, [] => true
  | i, c :: cs =>
    (match p.decl? c with
      | some (.ctor _ _ ind cidx np nf _) =>
        decide (ind = I) && decide (cidx = i) && decide (np = 0) && decide (nf = 0) &&
          !(some c == p.known.natZero) && !(some c == p.known.natSucc)
      | _ => false) && enumOk p I (i + 1) cs

/-! ## One instance, and the certificate -/

/-- **One instance resolves in the program as its shape says** (`ConstOk`, decided). -/
def entryOk (p : Program) (cert : Cert) (c : CId) (ls : Levels) (σ : Shape) : Bool :=
  match p.table.resolveOf c with
  | some (.prim op) =>
    if op.isPredicate then predOk p cert op σ
    else decide (σ = arrows (List.replicate op.arity .nat) .nat)
  | some (.eqn _ body) =>
    chkWith (fun e => synth cert.insts cert.datas cert.lets cert.str ls [] body e) (isLam body) σ
  | some (.csimp g us _) => decide ((g, us.map (evalUniv ls), σ) ∈ cert.insts)
  | some (.case r) =>
    match p.decl? r with
    | some (.recr _ _ _ np _ nmin ni ind _ _) =>
      (isOrdinary ((p.table.recKindOf r).map (fun (x : RecKind) => x.atLevels ls)) && casesOk p cert σ ind np nmin ni) ||
        (match (p.table.recKindOf r).map (fun (x : RecKind) => x.atLevels ls) with
          | some (RecKind.subsingleton _ srcs) => casesSubOk σ np nmin ni srcs
          | _ => false)
    | _ => false
  | some (.word w op _) => wordOk cert w op σ
  | some (.array ..) | some (.limb ..) => false
  | none =>
    match p.decl? c with
    | some (.defn .defn .safe _ _ v) =>
      chkWith (fun e => synth cert.insts cert.datas cert.lets cert.str ls [] v e) (isLam v) σ
    | some (.defn .opaq .safe _ _ v) =>
      p.table.isOpaqueByValue c &&
        chkWith (fun e => synth cert.insts cert.datas cert.lets cert.str ls [] v e) (isLam v) σ
    | some (.ctor _ _ _ _ np nf _) =>
      zeroOk p c np nf σ || succOk p c np nf σ || enumCtorOk cert c σ || dataCtorOk cert c ls σ ||
        ctorAnyOk p c np nf σ || wordCtorOk cert c ls σ
    | some (.recr _ _ _ np nmot nmin ni ind rules _) =>
      (isOrdinary ((p.table.recKindOf c).map (fun (x : RecKind) => x.atLevels ls)) && recrOk p cert ls σ ind np nmot nmin ni rules) ||
        (match (p.table.recKindOf c).map (fun (x : RecKind) => x.atLevels ls) with
          | some (RecKind.subsingleton _ srcs) => recrSubOk cert ls σ np nmot nmin ni rules srcs
          | _ => false)
    | _ => false

/-- **The check**: every instance resolves as its shape says, and every enumeration's
constructors are as listed. A certificate with array lists is refused: no value has an array
shape here. -/
def certOk (p : Program) (cert : Cert) : Bool :=
  (cert.insts.all fun e => entryOk p cert e.1 e.2.1 e.2.2) &&
    (cert.enums.all fun e => enumOk p e.1 0 e.2) &&
    (cert.datas.all fun D => ctorsOk p D 0 D.ctors && structOk p D) &&
    cert.words.all (wordEntryOk p cert) && (strEntryOk p cert && cert.arrLists.isEmpty)

/-! ## `entryOk` with an indexed instance lookup -/

/-- `NatMap.get?_setF` with a proof free of `Classical.choice` (the shape fences pin the
axioms of `certOkT_of_certOk`). -/
private theorem get?_setF_cf {α : Type} : ∀ (fuel : Nat) (m : NatMap α) (k : Nat)
    (x : Option α) (k' : Nat),
    k < fuel → (NatMap.setF fuel m k x).get? k' = if k' = k then x else m.get? k'
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, x, k', h => by
    rw [NatMap.get?_parts m k', NatMap.setF_succ_eq]
    obtain ⟨v, z, o⟩ := m.parts
    dsimp only
    have hz : ((0 : Nat) == 0) = true := rfl
    by_cases hk' : k' = 0
    · subst hk'
      by_cases hk : k = 0
      · subst hk
        simp only [hz, ↓reduceIte, NatMap.get?_node_eq]
      · have hk0 : (k == 0) = false := by simpa using hk
        rw [ite_eq_right (Ne.symm hk)]
        by_cases he : k % 2 = 0
        · have he' : (k % 2 == 0) = true := by simpa using he
          simp only [hk0, he', Bool.false_eq_true, ↓reduceIte, NatMap.get?_node_eq, hz]
        · have he' : (k % 2 == 0) = false := by simpa using he
          simp only [hk0, he', Bool.false_eq_true, ↓reduceIte, NatMap.get?_node_eq, hz]
    · have h0 : (k' == 0) = false := by simpa using hk'
      by_cases hk : k = 0
      · subst hk
        simp only [hz, ↓reduceIte, NatMap.get?_node_eq, h0, Bool.false_eq_true]
        rw [ite_eq_right hk']
      · have hk0 : (k == 0) = false := by simpa using hk
        by_cases he : k % 2 = 0
        · have he' : (k % 2 == 0) = true := by simpa using he
          simp only [hk0, he', h0, Bool.false_eq_true, ↓reduceIte, NatMap.get?_node_eq]
          by_cases he2 : k' % 2 = 0
          · have he2' : (k' % 2 == 0) = true := by simpa using he2
            simp only [he2', ↓reduceIte]
            rw [get?_setF_cf fuel z (k / 2) x (k' / 2) (by omega)]
            by_cases heq : k' = k
            · subst heq
              rw [ite_eq_left rfl, ite_eq_left rfl]
            · have hne : k' / 2 ≠ k / 2 := by omega
              rw [ite_eq_right hne, ite_eq_right heq]
          · have he2' : (k' % 2 == 0) = false := by simpa using he2
            have hne : k' ≠ k := by omega
            simp only [he2', Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right hne]
        · have he' : (k % 2 == 0) = false := by simpa using he
          simp only [hk0, he', h0, Bool.false_eq_true, ↓reduceIte, NatMap.get?_node_eq]
          by_cases he2 : k' % 2 = 0
          · have he2' : (k' % 2 == 0) = true := by simpa using he2
            have hne : k' ≠ k := by omega
            simp only [he2', ↓reduceIte]
            rw [ite_eq_right hne]
          · have he2' : (k' % 2 == 0) = false := by simpa using he2
            simp only [he2', Bool.false_eq_true, ↓reduceIte]
            rw [get?_setF_cf fuel o (k / 2) x (k' / 2) (by omega)]
            by_cases heq : k' = k
            · subst heq
              rw [ite_eq_left rfl, ite_eq_left rfl]
            · have hne : k' / 2 ≠ k / 2 := by omega
              rw [ite_eq_right hne, ite_eq_right heq]

/-- The instances grouped by constant, each group in list order. -/
def instIndex (l : List (CId × Levels × Shape)) : NatMap (List (Levels × Shape)) :=
  l.foldr (fun e m => m.insert e.1 ((e.2.1, e.2.2) :: m.getD e.1 [])) .empty

/-- `instsOf`, read from an index. -/
def instsAt (m : NatMap (List (Levels × Shape))) (c : CId) (ls : Levels) : List Shape :=
  (m.getD c []).filterMap fun e => if e.1 = ls then some e.2 else none

theorem instsAt_instIndex :
    ∀ (l : List (CId × Levels × Shape)) (c : CId) (ls : Levels),
      instsAt (instIndex l) c ls = instsOf l c ls
  | [], c, ls => by simp [instsAt, instIndex, NatMap.getD, NatMap.empty, NatMap.get?, instsOf]
  | (c', ls', σ) :: l, c, ls => by
    have ih := instsAt_instIndex l c ls
    have hidx : instIndex ((c', ls', σ) :: l)
        = (instIndex l).insert c' ((ls', σ) :: (instIndex l).getD c' []) := rfl
    unfold instsAt NatMap.getD at ih ⊢
    rw [hidx, NatMap.insert, get?_setF_cf _ _ _ _ _ (Nat.lt_succ_self _)]
    unfold instsOf
    by_cases hc : c = c'
    · subst hc
      rw [ite_eq_left rfl, Option.getD_some, List.filterMap_cons]
      by_cases hl : ls' = ls
      · rw [ite_eq_left hl, ite_eq_left ⟨rfl, hl⟩]
        exact congrArg _ ih
      · rw [ite_eq_right hl, ite_eq_right (fun h => hl h.2)]
        exact ih
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.1.symm)]
      exact ih

/-- `synth` with the instance lookup `look`. -/
def synthL (look : CId → Levels → List Shape) (datas : List DataDecl) (lets : List Shape)
    (str : Option Nat) (ls : Levels) :
    List Shape → Term → Exp → List Shape
  | Γ, .var i, _ => ((Γ[i]?).toList).flatMap parts
  | _, .natLit n, e =>
    .nat :: (match e with
      | .full (.natLt b) => if n < b then [.natLt b] else []
      | _ => [])
  | _, .strLit _, _ => .any :: str.toList.map .data
  | _, .sort _, _ => [.irr]
  | _, .pi _ _ _, _ => [.irr]
  | _, .const c us, _ => (look c (us.map (evalUniv ls))).flatMap parts
  | Γ, .app f a _ r, e =>
    let irr := r.irrAt ls
    let re := readsExp a
    let beta := isBetaLam f
    let asN := if irr || (re && !beta) then [] else synthL look datas lets str ls Γ a .none
    appStep irr re (isLam a) (fun e => synthL look datas lets str ls Γ a e) asN e
      (if beta then
        (if irr then [Shape.irr] else asN).flatMap fun σ =>
          synthL look datas lets str ls Γ f (.dom σ e)
      else synthL look datas lets str ls Γ f (fnExp e))
  | Γ, .lam b _ body, e =>
    match e with
    | .full (.fn σ τ) =>
      if b.propWhen.allowsBeta ls then
        if chkWith (fun e => synthL look datas lets str ls (σ :: Γ) body e) (isLam body) τ then
          [.fn σ τ]
        else []
      else []
    | .dom σ rest =>
      if b.propWhen.allowsBeta ls then
        (synthL look datas lets str ls (σ :: Γ) body rest).map fun τ => .fn σ τ
      else []
    | _ => []
  | Γ, .letE _ _ r _ v body, e =>
    if r.irrAt ls then synthL look datas lets str ls (.irr :: Γ) body e
    else
      let direct := (letShapes (synthL look datas lets str ls Γ v .none)).flatMap fun σ =>
        synthL look datas lets str ls (σ :: Γ) body e
      let fromLets := if isLam v then
          if hasLetLam v then
            lets.flatMap fun σ =>
              let bs := synthL look datas lets str ls (σ :: Γ) body e
              if bs.isEmpty then []
              else if chkWith (fun e => synthL look datas lets str ls Γ v e) true σ then bs
              else []
          else
            (letShapes (lets.filter fun σ =>
              chkWith (fun e => synthL look datas lets str ls Γ v e) true σ)).flatMap fun σ =>
              synthL look datas lets str ls (σ :: Γ) body e
        else []
      dedupShapes (direct ++ fromLets)
  | Γ, .proj s i e', _ =>
    dedupShapes (((synthL look datas lets str ls Γ e' .none).flatMap fun σ => projRes datas s i σ).flatMap parts)

theorem synthL_eq {look : CId → Levels → List Shape} {insts : List (CId × Levels × Shape)}
    (hl : ∀ c ls, look c ls = instsOf insts c ls) (datas : List DataDecl) (lets : List Shape)
    (str : Option Nat) (ls : Levels) :
    ∀ (t : Term) (Γ : List Shape) (e : Exp),
      synthL look datas lets str ls Γ t e = synth insts datas lets str ls Γ t e := by
  intro t
  induction t with
  | const c us => intro Γ e; simp [synthL, synth, hl]
  | app f a m r ihf iha =>
    intro Γ e
    rw [synthL.eq_def, synth.eq_def]
    simp only [ihf, iha]
  | lam b d body ihd ihb =>
    intro Γ e
    cases e with
    | full σ => cases σ <;> simp only [synthL, synth, ihb]
    | _ => simp only [synthL, synth, ihb]
  | letE nonDep m r ty v body _ ihv ihb => intro Γ e; simp only [synthL, synth, ihv, ihb]
  | natLit n =>
    intro Γ e
    cases e with
    | full σ => cases σ <;> rfl
    | _ => rfl
  | proj s i e' ih => intro Γ e; simp only [synthL, synth, ih]
  | _ => intro Γ e; simp only [synthL, synth]

/-- `entryOk` with `synth` read through the lookup `look` where it synthesizes a body. -/
def entryOkL (look : CId → Levels → List Shape) (p : Program) (cert : Cert) (c : CId)
    (ls : Levels) (σ : Shape) : Bool :=
  match p.table.resolveOf c with
  | some (.eqn _ body) =>
    chkWith (fun e => synthL look cert.datas cert.lets cert.str ls [] body e) (isLam body) σ
  | none =>
    match p.decl? c with
    | some (.defn .defn .safe _ _ v) =>
      chkWith (fun e => synthL look cert.datas cert.lets cert.str ls [] v e) (isLam v) σ
    | some (.defn .opaq .safe _ _ v) =>
      p.table.isOpaqueByValue c &&
        chkWith (fun e => synthL look cert.datas cert.lets cert.str ls [] v e) (isLam v) σ
    | _ => entryOk p cert c ls σ
  | _ => entryOk p cert c ls σ

theorem entryOkL_eq {look : CId → Levels → List Shape} {p : Program} {cert : Cert}
    (hl : ∀ c ls, look c ls = instsOf cert.insts c ls) (c : CId) (ls : Levels) (σ : Shape) :
    entryOkL look p cert c ls σ = entryOk p cert c ls σ := by
  have hs := synthL_eq hl cert.datas cert.lets cert.str ls
  unfold entryOkL
  split
  · rename_i body hres
    simp only [entryOk, hres, hs]
  · rename_i hres
    split
    · rename_i v hd
      simp only [entryOk, hres, hd, hs]
    · rename_i v hd
      simp only [entryOk, hres, hd, hs]
    · rfl
  · rfl

/-- `entryOk` through the index of `cert`'s instances. -/
theorem entryOkIdx_eq (p : Program) (cert : Cert) (c : CId) (ls : Levels) (σ : Shape) :
    entryOkL (instsAt (instIndex cert.insts)) p cert c ls σ = entryOk p cert c ls σ :=
  entryOkL_eq (instsAt_instIndex cert.insts) c ls σ

end IxCC.SrcShape
