import Lean
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Definitional closure manifest engine (SHA-256 over canonical kernel content)

Walks every constant reachable from a set of root declarations through the kernel's
view of declarations: the type of every constant, the value of every definition and
opaque constant, and the constructors and recursor rules of every inductive type.
Theorem proofs are not entered: by proof irrelevance a proof never contributes to what
a proposition means, so proofs may change freely while any change to a definition or
statement in the transitive closure changes the SHA-256 digest.

Each reached constant is canonically serialized as an alpha-equivalence DAG
(`Expr.eqv`, stripping binder names, binder annotations and metadata) and hashed with
pure-Lean SHA-256 (FIPS 180-4). The manifest is the sorted list of lines
`KIND DIGEST MODULE NAME` headed by the root list, Lean version and constant count.

Used by:
* `IxCK.Kernel.Admission.ClosureManifest` (`Ix.Kernel.Admission.checkBytes_has_model`,
  `checkBytesTiered_has_model`, `checkBytesUnder_strict_of_nil`);
* `Ix.Cert.ClosureManifest` (`Ix.Cert.CompileCorrect`). -/

namespace Ix.Kernel.Audit.ClosureManifest

open Lean Elab Command

/-! ## SHA-256 (FIPS 180-4), in Lean -/

/-- The SHA-256 round constants. -/
def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The SHA-256 initial hash value. -/
def sha256H0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- One compression of the 64-byte block of `m` at `off`. -/
def sha256Block (h : Array UInt32) (m : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  let mut i := 0
  while i < 16 do
    let p := off + (i <<< 2)
    let v := (m[p]!.toUInt32 <<< 24) ||| (m[p + 1]!.toUInt32 <<< 16) |||
      (m[p + 2]!.toUInt32 <<< 8) ||| m[p + 3]!.toUInt32
    w := w.set! i v
    i := i + 1
  while i < 64 do
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := ((x >>> 7) ||| (x <<< 25)) ^^^ ((x >>> 18) ||| (x <<< 14)) ^^^ (x >>> 3)
    let s1 := ((y >>> 17) ||| (y <<< 15)) ^^^ ((y >>> 19) ||| (y <<< 13)) ^^^ (y >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    i := i + 1
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut k := h[7]!
  i := 0
  while i < 64 do
    let s1 := ((e >>> 6) ||| (e <<< 26)) ^^^ ((e >>> 11) ||| (e <<< 21)) ^^^ ((e >>> 25) ||| (e <<< 7))
    let ch := g ^^^ (e &&& (f ^^^ g))
    let t1 := k + s1 + ch + sha256K[i]! + w[i]!
    let s0 := ((a >>> 2) ||| (a <<< 30)) ^^^ ((a >>> 13) ||| (a <<< 19)) ^^^ ((a >>> 22) ||| (a <<< 10))
    let maj := (a &&& (b ||| c)) ||| (b &&& c)
    let t2 := s0 + maj
    k := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
    i := i + 1
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g,
    h[7]! + k]

private def hexDigit (n : UInt32) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

private def pushHex32 (acc : String) (x : UInt32) : String :=
  (((((((acc.push (hexDigit ((x >>> 28) &&& 0xf)))
    |>.push (hexDigit ((x >>> 24) &&& 0xf)))
    |>.push (hexDigit ((x >>> 20) &&& 0xf)))
    |>.push (hexDigit ((x >>> 16) &&& 0xf)))
    |>.push (hexDigit ((x >>> 12) &&& 0xf)))
    |>.push (hexDigit ((x >>> 8) &&& 0xf)))
    |>.push (hexDigit ((x >>> 4) &&& 0xf)))
    |>.push (hexDigit (x &&& 0xf))

/-- The SHA-256 digest of `msg`, as 64 lowercase hexadecimal digits. -/
def sha256Hex (msg : ByteArray) : String := Id.run do
  let len := msg.size
  let mut m := msg.push 0x80
  while m.size % 64 != 56 do
    m := m.push 0
  let bits : UInt64 := len.toUInt64 * 8
  m := m.push (bits >>> 56).toUInt8
  m := m.push (bits >>> 48).toUInt8
  m := m.push (bits >>> 40).toUInt8
  m := m.push (bits >>> 32).toUInt8
  m := m.push (bits >>> 24).toUInt8
  m := m.push (bits >>> 16).toUInt8
  m := m.push (bits >>> 8).toUInt8
  m := m.push bits.toUInt8
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let mut w : Array UInt32 := Array.replicate 64 0
  let msz := m.size
  let mut off := 0
  while off < msz do
    let mut i := 0
    while i < 16 do
      let p := off + (i <<< 2)
      let v := (m[p]!.toUInt32 <<< 24) ||| (m[p + 1]!.toUInt32 <<< 16) |||
        (m[p + 2]!.toUInt32 <<< 8) ||| m[p + 3]!.toUInt32
      w := w.set! i v
      i := i + 1
    while i < 64 do
      let x := w[i - 15]!
      let y := w[i - 2]!
      let s0 := ((x >>> 7) ||| (x <<< 25)) ^^^ ((x >>> 18) ||| (x <<< 14)) ^^^ (x >>> 3)
      let s1 := ((y >>> 17) ||| (y <<< 15)) ^^^ ((y >>> 19) ||| (y <<< 13)) ^^^ (y >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
      i := i + 1
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut k := h7
    i := 0
    while i < 64 do
      let s1 := ((e >>> 6) ||| (e <<< 26)) ^^^ ((e >>> 11) ||| (e <<< 21)) ^^^ ((e >>> 25) ||| (e <<< 7))
      let ch := g ^^^ (e &&& (f ^^^ g))
      let t1 := k + s1 + ch + sha256K[i]! + w[i]!
      let s0 := ((a >>> 2) ||| (a <<< 30)) ^^^ ((a >>> 13) ||| (a <<< 19)) ^^^ ((a >>> 22) ||| (a <<< 10))
      let maj := (a &&& (b ||| c)) ||| (b &&& c)
      let t2 := s0 + maj
      k := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
      i := i + 1
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + k
    off := off + 64
  let mut out := ""
  out := pushHex32 out h0
  out := pushHex32 out h1
  out := pushHex32 out h2
  out := pushHex32 out h3
  out := pushHex32 out h4
  out := pushHex32 out h5
  out := pushHex32 out h6
  out := pushHex32 out h7
  return out

-- FIPS 180-4 test vectors.
#guard sha256Hex "".toUTF8 =
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard sha256Hex "abc".toUTF8 =
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sha256Hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard sha256Hex "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu".toUTF8 =
  "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"

/-! ## Canonical serialization of kernel content -/

/-- Unsigned LEB128. -/
partial def putNat (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then b.push n.toUInt8 else putNat (b.push ((n &&& 127) ||| 128).toUInt8) (n >>> 7)

def putStr (b : ByteArray) (s : String) : ByteArray :=
  let u := s.toUTF8
  (putNat b u.size).append u

def putBool (b : ByteArray) (x : Bool) : ByteArray := b.push (if x then 1 else 0)

def putName : ByteArray → Name → ByteArray
  | b, .anonymous => b.push 0
  | b, .str p s => putStr ((putName b p).push 1) s
  | b, .num p n => putNat ((putName b p).push 2) n

def putNames (b : ByteArray) (ns : List Name) : ByteArray :=
  ns.foldl putName (putNat b ns.length)

partial def putLevel : ByteArray → Level → Except String ByteArray
  | b, .zero => pure (b.push 0)
  | b, .succ l => putLevel (b.push 1) l
  | b, .max l r => do putLevel (← putLevel (b.push 2) l) r
  | b, .imax l r => do putLevel (← putLevel (b.push 3) l) r
  | b, .param n => pure (putName (b.push 4) n)
  | _, .mvar _ => throw "a universe metavariable in a declaration"

def putLevels (b : ByteArray) (ls : List Level) : Except String ByteArray :=
  ls.foldlM putLevel (putNat b ls.length)

/-- The serializer's state: the index of every subterm already written, and the stream. -/
structure SerState where
  ids : Std.HashMap Expr Nat := {}
  out : ByteArray := .empty

abbrev SerM := StateT SerState (Except String)

/-- Linearly-threaded expression serializer: mutates `ids` and `out` in-place (refcount 1),
writing the exact canonical alpha-equivalence DAG bytes with zero intermediate `ByteArray`
copies. -/
private partial def serExprFast (e : Expr) (ids : Std.HashMap Expr Nat) (out : ByteArray) :
    Except String (Nat × Std.HashMap Expr Nat × ByteArray) := do
  match e with
  | .mdata _ e' => serExprFast e' ids out
  | _ =>
    if let some i := ids[e]? then return (i, ids, out)
    match e with
    | .bvar i =>
      let idx := ids.size
      return (idx, ids.insert e idx, putNat (out.push 0) i)
    | .sort l =>
      let out ← putLevel (out.push 1) l
      let idx := ids.size
      return (idx, ids.insert e idx, out)
    | .const n ls =>
      let out ← putLevels (putName (out.push 2) n) ls
      let idx := ids.size
      return (idx, ids.insert e idx, out)
    | .app f a =>
      let (i, ids, out) ← serExprFast f ids out
      let (j, ids, out) ← serExprFast a ids out
      let idx := ids.size
      return (idx, ids.insert e idx, putNat (putNat (out.push 3) i) j)
    | .lam _ t b _ =>
      let (i, ids, out) ← serExprFast t ids out
      let (j, ids, out) ← serExprFast b ids out
      let idx := ids.size
      return (idx, ids.insert e idx, putNat (putNat (out.push 4) i) j)
    | .forallE _ t b _ =>
      let (i, ids, out) ← serExprFast t ids out
      let (j, ids, out) ← serExprFast b ids out
      let idx := ids.size
      return (idx, ids.insert e idx, putNat (putNat (out.push 5) i) j)
    | .letE _ t v b _ =>
      let (i, ids, out) ← serExprFast t ids out
      let (j, ids, out) ← serExprFast v ids out
      let (k, ids, out) ← serExprFast b ids out
      let idx := ids.size
      return (idx, ids.insert e idx, putNat (putNat (putNat (out.push 6) i) j) k)
    | .lit (.natVal n) =>
      let idx := ids.size
      return (idx, ids.insert e idx, putNat (out.push 7) n)
    | .lit (.strVal s) =>
      let idx := ids.size
      return (idx, ids.insert e idx, putStr (out.push 8) s)
    | .proj s i x =>
      let (j, ids, out) ← serExprFast x ids out
      let idx := ids.size
      return (idx, ids.insert e idx, putNat (putNat (putName (out.push 9) s) i) j)
    | .fvar _ => throw "a free variable in a declaration"
    | .mvar _ => throw "a metavariable in a declaration"
    | .mdata .. => throw "unreachable: metadata"

/-- Write `e` (each distinct subterm once, children first) and return its index. -/
partial def serExpr (e : Expr) : SerM Nat := fun s => do
  let (i, ids, out) ← serExprFast e s.ids s.out
  return (i, { ids, out })

def kindChar : ConstantInfo → Char
  | .axiomInfo _ => 'A'
  | .defnInfo _ => 'D'
  | .thmInfo _ => 'T'
  | .opaqueInfo _ => 'O'
  | .quotInfo _ => 'Q'
  | .inductInfo _ => 'I'
  | .ctorInfo _ => 'C'
  | .recInfo _ => 'R'

/-- The canonical bytes of a constant's kernel content. A theorem contributes its statement
only. -/
def constBytes (ci : ConstantInfo) : Except String ByteArray := do
  let (ty, ids, out) ← serExprFast ci.type (Std.HashMap.emptyWithCapacity 32) (ByteArray.emptyWithCapacity 256)
  let mut ids := ids
  let mut out := out
  let mut t := putNat (ByteArray.emptyWithCapacity 64) ty
  match ci with
  | .axiomInfo v => t := putBool t v.isUnsafe
  | .defnInfo v =>
    let (vi, ids', out') ← serExprFast v.value ids out
    ids := ids'; out := out'
    t := putNat t vi
    t := t.push (match v.safety with | .unsafe => 0 | .safe => 1 | .partial => 2)
    t := match v.hints with
      | .opaque => t.push 0
      | .abbrev => t.push 1
      | .regular h => putNat (t.push 2) h.toNat
    t := putNames t v.all
  | .thmInfo v => t := putNames t v.all
  | .opaqueInfo v =>
    let (vi, ids', out') ← serExprFast v.value ids out
    ids := ids'; out := out'
    t := putNat t vi
    t := putBool t v.isUnsafe
    t := putNames t v.all
  | .quotInfo v =>
    t := t.push (match v.kind with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3)
  | .inductInfo v =>
    t := putNat (putNat t v.numParams) v.numIndices
    t := putNames (putNames t v.all) v.ctors
    t := putNat t v.numNested
    t := putBool (putBool (putBool t v.isRec) v.isUnsafe) v.isReflexive
  | .ctorInfo v =>
    t := putName t v.induct
    t := putNat (putNat (putNat t v.cidx) v.numParams) v.numFields
    t := putBool t v.isUnsafe
  | .recInfo v =>
    t := putNames t v.all
    t := putNat (putNat (putNat (putNat t v.numParams) v.numIndices) v.numMotives) v.numMinors
    t := putNat t v.rules.length
    for r in v.rules do
      t := putName t r.ctor
      t := putNat t r.nfields
      let (ri, ids', out') ← serExprFast r.rhs ids out
      ids := ids'; out := out'
      t := putNat t ri
    t := putBool (putBool t v.k) v.isUnsafe
  let head := putNames (putName ((ByteArray.emptyWithCapacity 64).push (kindChar ci).toNat.toUInt8) ci.name)
    ci.levelParams
  return ((putNat head ids.size).append out).append t

/-- The constants a constant's kernel content names. A theorem's proof is not entered. -/
def constDeps (ci : ConstantInfo) : Array Name :=
  let ofExprs (es : List Expr) : Array Name :=
    es.foldl (fun acc e => acc ++ e.getUsedConstants) #[]
  match ci with
  | .axiomInfo v => ofExprs [v.type]
  | .defnInfo v => ofExprs [v.type, v.value] ++ v.all.toArray
  | .thmInfo v => ofExprs [v.type]
  | .opaqueInfo v => ofExprs [v.type, v.value] ++ v.all.toArray
  | .quotInfo v => ofExprs [v.type]
  | .inductInfo v => ofExprs [v.type] ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => ofExprs [v.type] ++ #[v.induct]
  | .recInfo v =>
    ofExprs (v.type :: v.rules.map (·.rhs)) ++ v.all.toArray ++ (v.rules.map (·.ctor)).toArray

/-- Every constant reachable from `roots` through `constDeps`. -/
def closureMany (env : Environment) (roots : Array Name) : Except String (Array ConstantInfo) := do
  let mut seen : Std.HashSet Name := Std.HashSet.emptyWithCapacity 1024
  let mut todo : Array Name := Array.mkEmpty 1024
  let mut out : Array ConstantInfo := Array.mkEmpty 1024
  for r in roots do
    unless seen.contains r do
      seen := seen.insert r
      todo := todo.push r
  let pushName (seen : Std.HashSet Name) (todo : Array Name) (d : Name) :
      Std.HashSet Name × Array Name :=
    if seen.contains d then (seen, todo) else (seen.insert d, todo.push d)
  let pushExpr (seen : Std.HashSet Name) (todo : Array Name) (e : Expr) :
      Std.HashSet Name × Array Name :=
    e.getUsedConstants.foldl (fun (s, t) d => pushName s t d) (seen, todo)
  let pushList (seen : Std.HashSet Name) (todo : Array Name) (ns : List Name) :
      Std.HashSet Name × Array Name :=
    ns.foldl (fun (s, t) d => pushName s t d) (seen, todo)
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    let some ci := env.find? n | throw s!"unknown constant {n}"
    out := out.push ci
    let (s', t') := match ci with
      | .axiomInfo v => pushExpr seen todo v.type
      | .defnInfo v =>
        let (s, t) := pushExpr seen todo v.type
        let (s, t) := pushExpr s t v.value
        pushList s t v.all
      | .thmInfo v => pushExpr seen todo v.type
      | .opaqueInfo v =>
        let (s, t) := pushExpr seen todo v.type
        let (s, t) := pushExpr s t v.value
        pushList s t v.all
      | .quotInfo v => pushExpr seen todo v.type
      | .inductInfo v =>
        let (s, t) := pushExpr seen todo v.type
        let (s, t) := pushList s t v.all
        pushList s t v.ctors
      | .ctorInfo v =>
        let (s, t) := pushExpr seen todo v.type
        pushName s t v.induct
      | .recInfo v =>
        let (s, t) := pushExpr seen todo v.type
        let (s, t) := v.rules.foldl (fun (s, t) r => pushExpr s t r.rhs) (s, t)
        let (s, t) := pushList s t v.all
        v.rules.foldl (fun (s, t) r => pushName s t r.ctor) (s, t)
    seen := s'
    todo := t'
  return out

/-- Every constant reachable from `root` through `constDeps`. -/
def closure (env : Environment) (root : Name) : Except String (Array ConstantInfo) :=
  closureMany env #[root]

/-- The manifest of `roots`'s closure: header lines, then one sorted line per constant. -/
def manifestMany (env : Environment) (roots : Array Name) : Except String (Array String) := do
  let cis ← closureMany env roots
  let modStrs := env.allImportedModuleNames.map toString
  let mut lines : Array String := Array.mkEmpty cis.size
  for ci in cis do
    let modName := match env.getModuleIdxFor? ci.name with
      | some i => modStrs[i]?.getD "?"
      | none => "-"
    let digest := sha256Hex (← constBytes ci)
    lines := lines.push s!"{kindChar ci} {digest} {modName} {ci.name}"
  let sorted := lines.qsort (· < ·)
  let rootsStr := ", ".intercalate (roots.toList.map toString)
  let header := #[
    s!"# definitional closure of {rootsStr}",
    s!"# lean {Lean.versionString} {Lean.githash}",
    s!"# constants {sorted.size}"]
  return header ++ sorted

/-- The manifest of a single `root`'s closure. -/
def manifest (env : Environment) (root : Name) : Except String (Array String) :=
  manifestMany env #[root]

/-- Lines of `a` not in `b`. -/
def missingFrom (a b : Array String) : Array String :=
  let sb : Std.HashSet String := b.foldl (·.insert ·) {}
  a.filter (!sb.contains ·)

/-- Resolve a repository-relative manifest path whether invoked from the repository root
or from a nested package directory such as `IxCK/`. -/
def resolveManifestPath (rel : System.FilePath) : IO System.FilePath := do
  if ← rel.pathExists then return rel
  let parent := System.FilePath.mk ".." / rel
  if ← parent.pathExists then return parent
  return rel

/-- Check the definitional closure of `roots` against `pinnedDigest`, and the committed
manifest file against the computed closure. When `writeEnvVar` is set to a non-empty path,
write the manifest there first and log its digest (still checking against `pinnedDigest` so
Lake never caches a stale `.olean` while regenerating). -/
def checkClosureManifest (roots : Array Name) (manifestPath : System.FilePath)
    (pinnedDigest : String) (writeEnvVar : String) : CommandElabM Unit := do
  let env ← getEnv
  let lines ← match manifestMany env roots with
    | .ok ls => pure ls
    | .error e => throwError "closure manifest: {e}"
  let mut text := ""
  let mut nA := 0; let mut nD := 0; let mut nT := 0; let mut nO := 0
  let mut nQ := 0; let mut nI := 0; let mut nC := 0; let mut nR := 0
  for l in lines do
    text := (text.append l).push '\n'
    let b := l.toUTF8
    if b.size >= 2 && b[1]! == 32 then
      match b[0]! with
      | 65 => nA := nA + 1
      | 68 => nD := nD + 1
      | 84 => nT := nT + 1
      | 79 => nO := nO + 1
      | 81 => nQ := nQ + 1
      | 73 => nI := nI + 1
      | 67 => nC := nC + 1
      | 82 => nR := nR + 1
      | _ => pure ()
  let digest := sha256Hex text.toUTF8
  let summary := s!"{lines.size - 3} constants (A={nA} D={nD} T={nT} O={nO} Q={nQ} I={nI} C={nC} R={nR})"
  if let some path ← IO.getEnv writeEnvVar then
    if !path.isEmpty then
      IO.FS.writeFile path text
      logInfo m!"closure manifest written to {path}: digest {digest}, {summary}"
  let resolvedPath ← resolveManifestPath manifestPath
  let mut committedText := ""
  try committedText ← IO.FS.readFile resolvedPath
  catch e => throwError "closure manifest: cannot read {resolvedPath}: {e.toMessageData}"
  if digest != pinnedDigest || committedText != text then
    let committed := (committedText.splitOn "\n").filter (· != "") |>.toArray
    let added := missingFrom lines committed
    let removed := missingFrom committed lines
    let render (xs : Array String) : String := "\n".intercalate (xs.toList.take 40)
    let rootsStr := ", ".intercalate (roots.toList.map toString)
    throwError (m!"the definitional closure of {rootsStr} differs from its pin: digest {digest}, " ++
      m!"pinned {pinnedDigest}; {summary}.\n" ++
      m!"Lines not in {resolvedPath} ({added.size}):\n{render added}\n" ++
      m!"Lines of {resolvedPath} not in the closure ({removed.size}):\n{render removed}")

end Ix.Kernel.Audit.ClosureManifest
