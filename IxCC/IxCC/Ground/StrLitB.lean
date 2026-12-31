import IxCC.Ground.StoredEnvB
import IxCC.Ground.EnvWFB
import IxCK.Kernel.Cached.CoreC

/-! # A string literal against a candidate form, checked by the cached kernel core

`strConvB env s t`: the certified cached core over `env` (verified mode, the kernel's fuel, the
annotator's `coreOf`) infers a type for the literal and for `t`, and decides them convertible.
The candidate `t` comes from `coreNf`, an untrusted deep normal form through the same core; only
the decisions are relied on. -/

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Term CId Program)

/-- The cached kernel core over `env`'s index. -/
@[instance_reducible] def litCore (env : KEnv) : Cached.CoreFnsI .anon :=
  Cached.coreKnotI .verified (mkFEnv env) checkFuel

/-- The core decides `a` and `b` convertible, from the empty memo. -/
def coreDefEqB (core : Cached.CoreFnsI .anon) (a b : KExpr) : Bool :=
  match core.defeq 0 a b {} with
  | .ok (true, _) => true
  | _ => false

/-- The core infers a type for `e`, from the empty memo. -/
def coreInfersB (core : Cached.CoreFnsI .anon) (e : KExpr) : Bool :=
  match core.infer 0 e {} with
  | .ok _ => true
  | .error _ => false

/-- Deep normal form by repeated head normalisation through the core, `n` bounding the depth;
a literal string head is expanded to the kernel's constructor form. -/
def coreNf (core : Cached.CoreFnsI .anon) : Nat → KExpr → Option KExpr
  | 0, _ => none
  | n + 1, e =>
    match core.whnf 0 e {} with
    | .ok (.lit (.natVal k), _) => some (.lit (.natVal k))
    | .ok (.sort u, _) => some (.sort u)
    | .ok (.lit (.strVal s), _) => coreNf core n (strLitToConstructor s)
    | .ok (w, _) =>
      match w.getAppFn with
      | .const .. => (w.getAppArgs.mapM (coreNf core n)).map (Expr.mkAppN w.getAppFn)
      | _ => none
    | .error _ => none

/-- The literal and `t` are closed, typed, and convertible. -/
def strConvB (env : KEnv) (s : String) (t : KExpr) : Bool :=
  let core := litCore env
  !t.hasFvar && t.looseBVarsBounded 0 && coreInfersB core (.lit (.strVal s)) &&
    coreInfersB core t &&
    coreDefEqB core (.lit (.strVal s)) t

/-! ## The literal's byte form

The kernel's normal form of a literal is `String.ofByteArray (ByteArray.mk (Array.mk.{0} UInt8
[b₀, …])) q`, each byte the tower `UInt8.ofBitVec (BitVec.ofFin 8 (Fin.mk 256 (lit bᵢ) zᵢ))`.
`strFormB` checks that shape at the keys of the program's pins (`strK`, compared exactly), the
bytes against the literal's UTF-8 encoding, and that `q` and every `zᵢ` is a proof (its inferred
type has type `Prop`). -/

/-- The core infers exactly `T` for `e`, from the empty memo. -/
def coreInferIsB (core : Cached.CoreFnsI .anon) (e T : KExpr) : Bool :=
  match core.infer 0 e {} with
  | .ok r => r.1 == T
  | .error _ => false

/-- `z` is a closed proof: its inferred type is closed and of type `Prop`. -/
def coreProofB (core : Cached.CoreFnsI .anon) (z : KExpr) : Bool :=
  !z.hasFvar && z.looseBVarsBounded 0 &&
  match core.infer 0 z {} with
  | .ok r => !r.1.hasFvar && r.1.looseBVarsBounded 0 && coreInferIsB core r.1 (.sort .zero)
  | .error _ => false

/-- The kernel keys a literal's byte form is read at: `String.ofByteArray`, `ByteArray.mk`,
`Array.mk`, the type `UInt8`, and the `UInt8` tower's three constructors. -/
structure StrKeys where
  ofBA : KKey
  baMk : KKey
  arrMk : KKey
  nil : KKey
  cons : KKey
  u8 : KKey
  wu : KKey
  wb : KKey
  wf : KKey

/-- The keys of the program's pins under `κ`. -/
def strKeys? (p : Program) (κ : CId → KKey) : Option StrKeys := do
  let cs ← p.known.stringOfByteArray
  let cb ← p.known.byteArrayMk
  let ca ← p.known.arrayMk
  let cn ← p.known.listNil
  let cc ← p.known.listCons
  let cu8 ← p.known.uint8
  let cU ← p.wordCtor? .w8
  let cB ← p.known.bitVecOfFin
  let cF ← p.known.finMk
  pure ⟨κ cs, κ cb, κ ca, κ cn, κ cc, κ cu8, κ cU, κ cB, κ cF⟩

/-- A byte's tower with proof `z`. -/
def byteK (ks : StrKeys) (n : Nat) (z : KExpr) : KExpr :=
  .app (.const ks.wu [])
    (.app (.app (.const ks.wb []) (litE 8))
      (.app (.app (.app (.const ks.wf []) (litE 256)) (litE n)) z))

/-- `List.{0} UInt8` of the given terms. -/
def byteListK (ks : StrKeys) : List KExpr → KExpr
  | [] => .app (.const ks.nil [.zero]) (.const ks.u8 [])
  | x :: xs =>
    .app (.app (.app (.const ks.cons [.zero]) (.const ks.u8 [])) x) (byteListK ks xs)

/-- The byte form of bytes `bs` (each with its tower's proof) and validity proof `q`. -/
def strK (ks : StrKeys) (bs : List (Nat × KExpr)) (q : KExpr) : KExpr :=
  .app (.app (.const ks.ofBA [])
      (.app (.const ks.baMk [])
        (.app (.app (.const ks.arrMk [.zero]) (.const ks.u8 []))
          (byteListK ks (bs.map fun b => byteK ks b.1 b.2)))))
    q

/-- A byte's number and proof, read off a tower (untrusted: `strFormB` compares the rebuilt
term). -/
def byteParts? : KExpr → Option (Nat × KExpr)
  | .app _ (.app _ (.app (.app (.app _ _) (.lit (.natVal n))) z)) => some (n, z)
  | _ => none

/-- The towers of a list term (untrusted). -/
def byteListParts? : KExpr → Option (List (Nat × KExpr))
  | .app (.app (.app _ _) x) xs => do
    let b ← byteParts? x
    let bs ← byteListParts? xs
    pure (b :: bs)
  | .app _ _ => some []
  | _ => none

/-- The bytes and the validity proof of a byte form (untrusted). -/
def strParts? : KExpr → Option (List (Nat × KExpr) × KExpr)
  | .app (.app _ (.app _ (.app _ l))) q => (byteListParts? l).map (·, q)
  | _ => none

/-- The depth bound of a literal's normal form, linear in its bytes. -/
def strNfFuel (s : String) : Nat := 4 * s.utf8ByteSize + 64

/-- The byte form `t` of `s` at `ks`, with its proofs: the rebuilt form is `t`, its bytes are
`s`'s UTF-8 encoding, and each of its proofs is one. -/
def strShapeB (core : Cached.CoreFnsI .anon) (ks : StrKeys) (s : String) (t : KExpr) : Bool :=
  match strParts? t with
  | none => false
  | some (bs, q) =>
    t == strK ks bs q && bs.map (·.1) == s.toUTF8.toList.map (·.toNat) &&
      (q :: bs.map (·.2)).all (coreProofB core)

/-- **A literal's byte form, checked**: the core's normal form of the literal is the byte form
at `ks` of exactly its UTF-8 bytes, its proofs are proofs, and it is convertible with the
literal. -/
def strFormB (env : KEnv) (ks : StrKeys) (s : String) : Bool :=
  match coreNf (litCore env) (strNfFuel s) (.lit (.strVal s)) with
  | none => false
  | some t => strShapeB (litCore env) ks s t && strConvB env s t

/-! ## The pins a literal's constructor form is built from, and a closure's literals -/

/-- `n` leading `∀`s, each at `never`. -/
def neverTeleB : Nat → KExpr → Bool
  | 0, _ => true
  | n + 1, .forallE _ b m => decide (m.pw = .never) && neverTeleB n b
  | _ + 1, _ => false

/-- `k` is stored as a constructor of `np` parameters and `nf` fields at level parameters `lps`,
its type `np + nf` leading `∀`s at `never`. -/
def ctorTeleB (env : KEnv) (k : KKey) (np nf : Nat) (lps : List LevelParam) : Bool :=
  match env.find? k with
  | some (.ctorInfo cv np' nf') =>
    np' == np && nf' == nf && cv.levelParams == lps && neverTeleB (np + nf) cv.type
  | _ => false

/-- **The pins of E9's constructor form** (`Src.Program.strExpand?`), all present: in
the closure, stored as constructors at the expected arities with `never` telescopes, the
monomorphic ones without level parameters and the `Array`/`List` ones with one. -/
def strPinsB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (Sl : List CId) : Bool :=
  match p.known.stringOfByteArray, p.known.byteArrayMk, p.wordCtor? .w8, p.known.bitVecOfFin,
      p.known.finMk, p.known.arrayMk, p.known.listNil, p.known.listCons with
  | some cs, some cb, some cU, some cB, some cF, some ca, some cn, some cc =>
    [(cs, 0, 2), (cb, 0, 1), (cU, 0, 1), (cB, 1, 1), (cF, 1, 2)].all (fun (c, np, nf) =>
      decide (c ∈ Sl) && lpsOf c == [] && ctorTeleB env (κ c) np nf []) &&
    [(ca, 1, 1), (cn, 1, 0), (cc, 1, 2)].all (fun (c, np, nf) =>
      decide (c ∈ Sl) && (lpsOf c).length == 1 && ctorTeleB env (κ c) np nf (lpsOf c))
  | _, _, _, _, _, _, _, _ => false

/-- **The literals of a closure, checked** (vacuous where it has none, or where E9 is stuck for
want of `String.ofByteArray`): the environment's stored facts the kernel's rules read, the pins of
E9's constructor form, and each literal's byte form. -/
def strLitsB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (Sl : List CId) : Bool :=
  match closureStrs p Sl, strKeys? p κ with
  | [], _ => true
  | _, none => p.known.stringOfByteArray.isNone
  | lits, some ks =>
    storedEnvB env && envWFB env && strPinsB p env κ lpsOf Sl && lits.all (strFormB env ks)

end IxCC.Grounding
