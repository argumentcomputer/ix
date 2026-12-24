/-
  Ix.Frontend.Parser.Trie: Pure, total, non-nested UTF-8 byte prefix trie for
  maximal-munch tokenization in the Ix Frontend parser.

  Keys are `Sym` (`ByteList`), so every comparison is pure `Nat.beq`/`Nat.ble`
  with zero `Char`, zero `String`, and zero `Lit.str`!
-/
module

public import Ix.Frontend.Sym

@[expose] public section

namespace Ix.Frontend.Parser

/-- Sorted linked list of byte edges `(key, val, children, next)`.
    Strictly non-nested and non-mutual so `IxCC` compiles every match to an
    unboxed `case` with zero `S25` nested-recursor overhead. -/
inductive TrieEdge (α : Type) where
  | nil : TrieEdge α
  | cons (key : Nat) (val : Option α) (children : TrieEdge α) (next : TrieEdge α) : TrieEdge α
  deriving Repr, Inhabited

/-- A pure UTF-8 byte trie for maximal-munch operator and punctuation matching. -/
structure Trie (α : Type) where
  val      : Option α
  children : TrieEdge α
  deriving Repr, Inhabited

namespace Trie

/-- The empty trie. -/
def empty {α : Type} : Trie α := { val := none, children := .nil }

/-- Find the edge `(val, children)` for byte `b` in a sorted `TrieEdge` chain. -/
def findEdgeNat? {α : Type} (b : Nat) : TrieEdge α → Option (Option α × TrieEdge α)
  | .nil => none
  | .cons k v ch rest =>
    if Nat.beq b k then some (v, ch)
    else if Nat.ble (Nat.add b 1) k then none
    else findEdgeNat? b rest

/-- Build a single-branch `TrieEdge` chain for `b :: bs` (structurally recursive on `Sym`). -/
def singletonEdge {α : Type} (b : Nat) : Sym → α → TrieEdge α
  | .nil, v => .cons b (some v) .nil .nil
  | .cons b2 bs2, v => .cons b none (singletonEdge b2 bs2 v) .nil

/-- Insert a non-empty byte path `b :: bs` into a sorted `TrieEdge` chain (structurally recursive on `TrieEdge`). -/
def insertEdge {α : Type} : TrieEdge α → Nat → Sym → α → TrieEdge α
  | .nil, b, bs, v => singletonEdge b bs v
  | .cons k kv kch rest, b, bs, v =>
    if Nat.beq b k then
      match bs with
      | .nil => .cons k (some v) kch rest
      | .cons b2 bs2 => .cons k kv (insertEdge kch b2 bs2 v) rest
    else if Nat.ble (Nat.add b 1) k then
      match bs with
      | .nil => .cons b (some v) .nil (.cons k kv kch rest)
      | .cons b2 bs2 => .cons b none (singletonEdge b2 bs2 v) (.cons k kv kch rest)
    else
      .cons k kv kch (insertEdge rest b bs v)

/-- Insert a `Sym` (`ByteList`) key into the trie. -/
def insert {α : Type} (t : Trie α) : Sym → α → Trie α
  | .nil, v => { val := some v, children := t.children }
  | .cons b bs, v => { val := t.val, children := insertEdge t.children b bs v }

/-- Strictly fold a list of `Sym` tokens into a `Trie Sym`. -/
def ofSymbolsLoop : Trie Sym → List Sym → Trie Sym
  | t, [] => t
  | t, s :: ss => ofSymbolsLoop (t.insert s s) ss

/-- Build a trie from a list of `Sym` tokens (mapping each token to itself). -/
def ofSymbols (syms : List Sym) : Trie Sym :=
  ofSymbolsLoop empty syms

/-- Exact lookup of a `Sym` key inside a `TrieEdge` chain. -/
def findExactEdge? {α : Type} : TrieEdge α → Sym → Option α
  | _, .nil => none
  | edges, .cons b bs =>
    match findEdgeNat? b edges with
    | none => none
    | some (v, ch) =>
      match bs with
      | .nil => v
      | _ => findExactEdge? ch bs

/-- Exact lookup of a `Sym` key in the trie. -/
def findExact? {α : Type} (t : Trie α) : Sym → Option α
  | .nil => t.val
  | .cons b bs => findExactEdge? t.children (.cons b bs)

/-- Match the longest prefix in `rem : Sym`, tracking byte position `idx` and remaining tail `rem`. -/
def matchPrefixEdges {α : Type} (idx : Nat) (best : Option (α × Nat × Sym)) :
    Sym → TrieEdge α → Option (α × Nat × Sym)
  | .nil, _ => best
  | .cons b bs, edges =>
    match findEdgeNat? b edges with
    | none => best
    | some (v, ch) =>
      let idx1 := Nat.add idx 1
      let best1 := match v with
        | some a => some (a, idx1, bs)
        | none   => best
      matchPrefixEdges idx1 best1 bs ch

/-- Match the longest prefix in `rem : Sym`, returning `(val, stopPos, afterBytes)`. -/
def matchPrefixBytes {α : Type} (idx : Nat) (best : Option (α × Nat × Sym))
    (rem : Sym) (t : Trie α) : Option (α × Nat × Sym) :=
  let best0 := match t.val with
    | some v => some (v, idx, rem)
    | none   => best
  matchPrefixEdges idx best0 rem t.children

end Trie

end Ix.Frontend.Parser
