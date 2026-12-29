import IxOS.PreIxon
import IxOS.FsAbi
import IxOS.FsCore

/-!
# `IxOS.IxStoreCore` — Pure-Ix JJ-Like Semantic VCS Engine over `PreIxon`

100% pure-`Init`, zero-`NatLib`, first-order, `IxCC --ixos`-compilable semantic version
control engine operating directly on **`IxOS.PreIxon`** definitions (`PreDecl`, `PreExpr`,
`PreModule`) — designed to run natively as a persistent-heap IxOS SIP inside `ixFS`.

## Key Semantic VCS Capabilities (Jujutsu + `ix-store` on `PreIxon`)
1. **α-Invariant Content-Addressed Definitions (`hashPreDeclFast`):**
   Every `PreDecl` is α-normalized (`stripPreDecl`, keeping public structure field names)
   and hashed via pure-Ix BLAKE3-256 (`IxOS.Blake3.blake3Bytes`), matching
   `IxOS.PreIxon.hashPreDecl` byte-for-byte with zero `NatLib` dependencies. Renaming local
   binders produces the exact same `declHash` and deduplicates automatically.
2. **Semantic Namespace Trees (`SemTree`) with First-Class Per-Definition Conflicts:**
   Commits map qualified declaration names to `TreeValue.resolved declHash` or
   `TreeValue.conflict base sides`. Edits to different declarations (even from the same
   source file) or α-equivalent edits to the same declaration NEVER conflict; genuinely
   divergent edits are recorded as first-class conflicts that never block rebase or checkout.
3. **True Jujutsu Commit Model (`changeId` vs `commitId` + Predecessors):**
   Every commit carries an immutable content-addressed `commitId` and a stable logical
   `changeId` preserved across working-copy amends, `describe`, `resolveConflict`,
   `cascadeRename`, and automatic descendant rebases, with full `predecessors` evolution.
4. **Working Copy IS a Commit + Automatic Descendant Rebasing:**
   No staging area. Mutating a workspace (`putDecl`, `deleteDecl`, `cascadeRename`,
   `describe`, `resolveConflict`) amends the workspace's working-copy commit and
   automatically rebases all descendants in topological `seq` order via 3-way semantic
   tree merge (`mergeSemTrees`), moving bookmarks and other workspaces cleanly.
5. **Cascading Semantic Rename (`cascadeRename`) & Reverse Dependency Graph:**
   Extracts declaration reference dependencies directly from `PreExpr` (`extractPreDeclDeps`),
   supports `dependentsOf` queries, and atomically renames a definition together with every
   reference to it across the active workspace tree (`renameRefsInPreDecl`).
6. **Append-Only Operation Log (`OpEntry`) & Instant `undo`:**
   Every mutation snapshots `(workspaces, bookmarks)` into an append-only `OpLog`; `undo`
   restores the prior operation state cleanly (and records itself so `undo` is undoable).
-/

set_option autoImplicit false

namespace IxOS.IxStoreCore

open IxOS.PreIxon
open IxOS.Fs
open IxOS.Abi
open IxOS.FsAbi
open IxOS.FsCore
open IxOS.Blake3

/-! ## 1. Zero-`NatLib` Canonical `PreIxon` Codec & α-Invariant Hashing -/

/-- Lexicographic string comparison (`<`, zero `NatLib`). -/
def strLt (a b : String) : Bool :=
  bytesLt (bytesOfStr a) (bytesOfStr b)

/-- Lexicographic `Hash256` comparison (`<`, zero `NatLib`). -/
def hashLt (a b : Hash256) : Bool :=
  if !u64Eq a.h0 b.h0 then u64LtFull a.h0 b.h0
  else if !u64Eq a.h1 b.h1 then u64LtFull a.h1 b.h1
  else if !u64Eq a.h2 b.h2 then u64LtFull a.h2 b.h2
  else if !u64Eq a.h3 b.h3 then u64LtFull a.h3 b.h3
  else if !u64Eq a.h4 b.h4 then u64LtFull a.h4 b.h4
  else if !u64Eq a.h5 b.h5 then u64LtFull a.h5 b.h5
  else if !u64Eq a.h6 b.h6 then u64LtFull a.h6 b.h6
  else u64LtFull a.h7 b.h7

/-- Unsigned LEB128 encoding on `UInt64` (exact parity with `PreIxon.encNat`, zero `NatLib`). -/
def encU64LebGo (fuel : UInt64) (n : UInt64) : List UInt8 :=
  match _h : fuel.toNat with
  | 0 => [(n &&& 0x7F).toUInt8]
  | _ + 1 =>
    if u64LtFull n 128 then [n.toUInt8]
    else (((n &&& 0x7F) ||| 0x80).toUInt8) :: encU64LebGo (fuel - 1) (n >>> 7)
termination_by fuel.toNat
decreasing_by exact u64_sub_one_lt (by omega)

def encU64Leb (n : UInt64) : List UInt8 :=
  encU64LebGo 10 n

/-- Unsigned LEB128 decoding on `UInt64` (zero `NatLib`). -/
def decU64LebGo (fuel : UInt64) (bs : List UInt8) (acc shift : UInt64) :
    Option (UInt64 × List UInt8) :=
  match _h : fuel.toNat with
  | 0 => none
  | _ + 1 =>
    match bs with
    | [] => none
    | b :: rest =>
      let v := b.toUInt64
      if u64LtFull v 128 then some (acc ||| (v <<< shift), rest)
      else decU64LebGo (fuel - 1) rest (acc ||| ((v &&& 0x7F) <<< shift)) (shift + 7)
termination_by fuel.toNat
decreasing_by exact u64_sub_one_lt (by omega)

def decU64Leb (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  decU64LebGo 10 bs 0 0

def encU32LEFast (w : UInt64) : List UInt8 :=
  [ (w &&& 0xFF).toUInt8,
    ((w >>> 8) &&& 0xFF).toUInt8,
    ((w >>> 16) &&& 0xFF).toUInt8,
    ((w >>> 24) &&& 0xFF).toUInt8 ]

def encStringFast (s : String) : List UInt8 :=
  let bs := bytesOfStr s
  listApp (encU64Leb (listLenU64 bs)) bs

def encHash256LEFast (h : Hash256) : List UInt8 :=
  listApp (encU32LEFast h.h0)
    (listApp (encU32LEFast h.h1)
      (listApp (encU32LEFast h.h2)
        (listApp (encU32LEFast h.h3)
          (listApp (encU32LEFast h.h4)
            (listApp (encU32LEFast h.h5)
              (listApp (encU32LEFast h.h6) (encU32LEFast h.h7)))))))

def encStringListItems : List String → List UInt8
  | [] => []
  | s :: rest => listApp (encStringFast s) (encStringListItems rest)

def encStringListFast (xs : List String) : List UInt8 :=
  listApp (encU64Leb (listLenU64 xs)) (encStringListItems xs)

def encPreLevelFast : PreLevel → List UInt8
  | .zero => [0]
  | .succ l => 1 :: encPreLevelFast l
  | .max a b => 2 :: listApp (encPreLevelFast a) (encPreLevelFast b)
  | .imax a b => 3 :: listApp (encPreLevelFast a) (encPreLevelFast b)
  | .param s => 4 :: encStringFast s
  | .hole => [5]

def encPreLevelItems : List PreLevel → List UInt8
  | [] => []
  | l :: rest => listApp (encPreLevelFast l) (encPreLevelItems rest)

def encPreLevelsFast (xs : List PreLevel) : List UInt8 :=
  listApp (encU64Leb (listLenU64 xs)) (encPreLevelItems xs)

def encPreLitFast : PreLit → List UInt8
  | .nat n => 0 :: encU64Leb (UInt64.ofNat n)
  | .str s => 1 :: encStringFast s
  | .char c => 2 :: encU32LEFast c.toUInt64

def encPreRefFast : PreRef → List UInt8
  | .name s => 0 :: encStringFast s
  | .hash h => 1 :: encHash256LEFast h

def encPreRefItems : List PreRef → List UInt8
  | [] => []
  | r :: rest => listApp (encPreRefFast r) (encPreRefItems rest)

def encPreRefsFast (xs : List PreRef) : List UInt8 :=
  listApp (encU64Leb (listLenU64 xs)) (encPreRefItems xs)

def encFieldRefFast : FieldRef → List UInt8
  | .named s => 0 :: encStringFast s
  | .idx i => 1 :: encU64Leb (UInt64.ofNat i)

def encArgKindFast : ArgKind → List UInt8
  | .explicit => [0]
  | .named k => 1 :: encStringFast k

def encBinderInfoFast : BinderInfo → UInt8
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

def encPreDefKindFast : PreDefKind → UInt8
  | .defn => 0
  | .abbrev => 1
  | .theorem => 2
  | .opaque => 3
  | .instance => 4

def encPreIndKindFast : PreIndKind → UInt8
  | .inductive => 0
  | .structure => 1
  | .class => 2

mutual
  def encOptExprFast : Option PreExpr → List UInt8
    | none => [0]
    | some e => 1 :: encPreExprFast e

  def encPreBinderFast : PreBinder → List UInt8
    | .mk nm bi ty? => listApp (encStringFast nm) (encBinderInfoFast bi :: encOptExprFast ty?)

  def encBindersItemsFast : List PreBinder → List UInt8
    | [] => []
    | b :: rest => listApp (encPreBinderFast b) (encBindersItemsFast rest)

  def encBindersFast (bs : List PreBinder) : List UInt8 :=
    listApp (encU64Leb (listLenU64 bs)) (encBindersItemsFast bs)

  def encPreArgFast : PreArg → List UInt8
    | .mk k e => listApp (encArgKindFast k) (encPreExprFast e)

  def encPreArgsItemsFast : List PreArg → List UInt8
    | [] => []
    | a :: rest => listApp (encPreArgFast a) (encPreArgsItemsFast rest)

  def encPreArgsFast (xs : List PreArg) : List UInt8 :=
    listApp (encU64Leb (listLenU64 xs)) (encPreArgsItemsFast xs)

  def encFormArgFast : FormArg → List UInt8
    | .expr e => 0 :: encPreExprFast e
    | .bind bs b => 1 :: listApp (encBindersFast bs) (encFormArgFast b)
    | .seq xs => 2 :: listApp (encU64Leb (listLenU64 xs)) (encFormArgsItemsFast xs)
    | .kv k v => 3 :: listApp (encStringFast k) (encFormArgFast v)
    | .tag s => 4 :: encStringFast s

  def encFormArgsItemsFast : List FormArg → List UInt8
    | [] => []
    | a :: rest => listApp (encFormArgFast a) (encFormArgsItemsFast rest)

  def encFormArgsFast (xs : List FormArg) : List UInt8 :=
    listApp (encU64Leb (listLenU64 xs)) (encFormArgsItemsFast xs)

  def encPreExprFast : PreExpr → List UInt8
    | .var i => 0 :: encU64Leb (UInt64.ofNat i)
    | .ref r us => 1 :: listApp (encPreRefFast r) (encPreLevelsFast us)
    | .sort l => 2 :: encPreLevelFast l
    | .lit v => 3 :: encPreLitFast v
    | .hole none => [4, 0]
    | .hole (some s) => 4 :: 1 :: encStringFast s
    | .app atF fn args =>
      5 :: (if atF then 1 else 0) :: listApp (encPreExprFast fn) (encPreArgsFast args)
    | .lam bs body => 6 :: listApp (encBindersFast bs) (encPreExprFast body)
    | .pi bs ret => 7 :: listApp (encBindersFast bs) (encPreExprFast ret)
    | .letE b val body =>
      8 :: listApp (encPreBinderFast b) (listApp (encPreExprFast val) (encPreExprFast body))
    | .ann e ty => 9 :: listApp (encPreExprFast e) (encPreExprFast ty)
    | .proj e f => 10 :: listApp (encPreExprFast e) (encFieldRefFast f)
    | .form h args => 11 :: listApp (encPreRefFast h) (encFormArgsFast args)
end

def encPreCtorFast (c : PreCtor) : List UInt8 :=
  listApp (encStringFast c.name) (listApp (encBindersFast c.binders) (encOptExprFast c.retTy?))

def encPreCtorsItemsFast : List PreCtor → List UInt8
  | [] => []
  | c :: rest => listApp (encPreCtorFast c) (encPreCtorsItemsFast rest)

def encPreCtorsFast (cs : List PreCtor) : List UInt8 :=
  listApp (encU64Leb (listLenU64 cs)) (encPreCtorsItemsFast cs)

mutual
  def encPreDeclFast : PreDecl → List UInt8
    | .defn k nm us bs rt bd attrs =>
      0 :: encPreDefKindFast k ::
        listApp (encStringFast nm)
          (listApp (encStringListFast us)
            (listApp (encBindersFast bs)
              (listApp (encOptExprFast rt)
                (listApp (encPreExprFast bd) (encStringListFast attrs)))))
    | .axio nm us bs rt attrs =>
      1 :: listApp (encStringFast nm)
        (listApp (encStringListFast us)
          (listApp (encBindersFast bs)
            (listApp (encPreExprFast rt) (encStringListFast attrs))))
    | .induct k nm us ps rt cs attrs =>
      2 :: encPreIndKindFast k ::
        listApp (encStringFast nm)
          (listApp (encStringListFast us)
            (listApp (encBindersFast ps)
              (listApp (encOptExprFast rt)
                (listApp (encPreCtorsFast cs) (encStringListFast attrs)))))
    | .mutual ds =>
      3 :: listApp (encU64Leb (listLenU64 ds)) (encPreDeclsItemsFast ds)

  def encPreDeclsItemsFast : List PreDecl → List UInt8
    | [] => []
    | d :: rest => listApp (encPreDeclFast d) (encPreDeclsItemsFast rest)
end

/-- Canonical `.ixp` (`"IXPR"\x01`) encoding of a `PreModule` (zero `NatLib`, byte-identical
to `IxOS.PreIxon.encodePreModule` for all 64-bit `Nat`s; directly consumable by
`lean-frontend-native --from-pre`). -/
def encodePreModuleFastBytes (m : PreModule) : List UInt8 :=
  0x49 :: 0x58 :: 0x50 :: 0x52 :: 0x01 ::
    listApp (encPreRefsFast m.imports)
      (listApp (encU64Leb (listLenU64 m.decls)) (encPreDeclsItemsFast m.decls))

def encodePreModuleFast (m : PreModule) : ByteArray :=
  byteArrayOfList (encodePreModuleFastBytes m)

/-- α-invariant 256-bit BLAKE3 content hash of a `PreDecl` (zero `NatLib`, exact parity
with `IxOS.PreIxon.hashPreDecl`). -/
def hashPreDeclFast (d : PreDecl) : Hash256 :=
  blake3Bytes (encPreDeclFast (stripPreDecl d))

/-- Primary qualified declaration name of a `PreDecl`. -/
def preDeclName : PreDecl → String
  | .defn _ nm _ _ _ _ _ => nm
  | .axio nm _ _ _ _ => nm
  | .induct _ nm _ _ _ _ _ => nm
  | .mutual (d :: _) => preDeclName d
  | .mutual [] => ""

/-! ## 2. Semantic Dependency Extraction & Cascading Reference Rewrite (`PreIxon`) -/

def strInList (s : String) : List String → Bool
  | [] => false
  | x :: rest => if strEq x s then true else strInList s rest

def insertSortedUniqueStr (s : String) : List String → List String
  | [] => [s]
  | x :: rest =>
    if strEq s x then x :: rest
    else if strLt s x then s :: x :: rest
    else x :: insertSortedUniqueStr s rest

mutual
  def collectOptExprDeps (acc : List String) : Option PreExpr → List String
    | none => acc
    | some e => collectExprDeps acc e

  def collectBindersDeps (acc : List String) : List PreBinder → List String
    | [] => acc
    | .mk _ _ ty? :: rest => collectBindersDeps (collectOptExprDeps acc ty?) rest

  def collectArgsDeps (acc : List String) : List PreArg → List String
    | [] => acc
    | .mk _ e :: rest => collectArgsDeps (collectExprDeps acc e) rest

  def collectFormArgDeps (acc : List String) : FormArg → List String
    | .expr e => collectExprDeps acc e
    | .bind bs b => collectFormArgDeps (collectBindersDeps acc bs) b
    | .seq xs => collectFormArgsDeps acc xs
    | .kv _ v => collectFormArgDeps acc v
    | .tag _ => acc

  def collectFormArgsDeps (acc : List String) : List FormArg → List String
    | [] => acc
    | a :: rest => collectFormArgsDeps (collectFormArgDeps acc a) rest

  def collectExprDeps (acc : List String) : PreExpr → List String
    | .var _ => acc
    | .ref (.name nm) _ => insertSortedUniqueStr nm acc
    | .ref (.hash _) _ => acc
    | .sort _ => acc
    | .lit _ => acc
    | .hole _ => acc
    | .app _ fn args => collectArgsDeps (collectExprDeps acc fn) args
    | .lam bs body => collectExprDeps (collectBindersDeps acc bs) body
    | .pi bs ret => collectExprDeps (collectBindersDeps acc bs) ret
    | .letE (.mk _ _ ty?) val body =>
      collectExprDeps (collectExprDeps (collectOptExprDeps acc ty?) val) body
    | .ann e ty => collectExprDeps (collectExprDeps acc e) ty
    | .proj e _ => collectExprDeps acc e
    | .form (.name head) args =>
      collectFormArgsDeps (insertSortedUniqueStr head acc) args
    | .form (.hash _) args =>
      collectFormArgsDeps acc args
end

def collectCtorsDeps (acc : List String) : List PreCtor → List String
  | [] => acc
  | c :: rest =>
    collectCtorsDeps (collectOptExprDeps (collectBindersDeps acc c.binders) c.retTy?) rest

mutual
  def collectDeclDeps (acc : List String) : PreDecl → List String
    | .defn _ _ _ bs rt? bd _ =>
      collectExprDeps (collectOptExprDeps (collectBindersDeps acc bs) rt?) bd
    | .axio _ _ bs rt _ =>
      collectExprDeps (collectBindersDeps acc bs) rt
    | .induct _ _ _ ps rt? cs _ =>
      collectCtorsDeps (collectOptExprDeps (collectBindersDeps acc ps) rt?) cs
    | .mutual ds => collectDeclsDeps acc ds

  def collectDeclsDeps (acc : List String) : List PreDecl → List String
    | [] => acc
    | d :: rest => collectDeclsDeps (collectDeclDeps acc d) rest
end

/-- Extract sorted deduplicated symbolic references from a `PreDecl`. -/
def extractPreDeclDeps (d : PreDecl) : List String :=
  collectDeclDeps [] d

/-- Rewrite symbolic reference `oldName` → `newName` throughout a `PreRef`. -/
def renamePreRef (oldName newName : String) : PreRef → PreRef
  | .name s => if strEq s oldName then .name newName else .name s
  | .hash h => .hash h

mutual
  def renameOptExpr (oldName newName : String) : Option PreExpr → Option PreExpr
    | none => none
    | some e => some (renamePreExpr oldName newName e)

  def renameBinder (oldName newName : String) : PreBinder → PreBinder
    | .mk nm bi ty? => .mk nm bi (renameOptExpr oldName newName ty?)

  def renameBinders (oldName newName : String) : List PreBinder → List PreBinder
    | [] => []
    | b :: rest => renameBinder oldName newName b :: renameBinders oldName newName rest

  def renamePreArgs (oldName newName : String) : List PreArg → List PreArg
    | [] => []
    | .mk k e :: rest => .mk k (renamePreExpr oldName newName e) :: renamePreArgs oldName newName rest

  def renameFormArg (oldName newName : String) : FormArg → FormArg
    | .expr e => .expr (renamePreExpr oldName newName e)
    | .bind bs b => .bind (renameBinders oldName newName bs) (renameFormArg oldName newName b)
    | .seq xs => .seq (renameFormArgs oldName newName xs)
    | .kv k v => .kv k (renameFormArg oldName newName v)
    | .tag s => .tag (if strEq s oldName then newName else s)

  def renameFormArgs (oldName newName : String) : List FormArg → List FormArg
    | [] => []
    | a :: rest => renameFormArg oldName newName a :: renameFormArgs oldName newName rest

  def renamePreExpr (oldName newName : String) : PreExpr → PreExpr
    | .var i => .var i
    | .ref r us => .ref (renamePreRef oldName newName r) us
    | .sort l => .sort l
    | .lit v => .lit v
    | .hole h => .hole h
    | .app atF fn args =>
      .app atF (renamePreExpr oldName newName fn) (renamePreArgs oldName newName args)
    | .lam bs body =>
      .lam (renameBinders oldName newName bs) (renamePreExpr oldName newName body)
    | .pi bs ret =>
      .pi (renameBinders oldName newName bs) (renamePreExpr oldName newName ret)
    | .letE b val body =>
      .letE (renameBinder oldName newName b)
        (renamePreExpr oldName newName val) (renamePreExpr oldName newName body)
    | .ann e ty => .ann (renamePreExpr oldName newName e) (renamePreExpr oldName newName ty)
    | .proj e f => .proj (renamePreExpr oldName newName e) f
    | .form h args => .form (renamePreRef oldName newName h) (renameFormArgs oldName newName args)
end

def renamePreCtors (oldName newName : String) : List PreCtor → List PreCtor
  | [] => []
  | c :: rest =>
    { name := c.name
      binders := renameBinders oldName newName c.binders
      retTy? := renameOptExpr oldName newName c.retTy? } ::
    renamePreCtors oldName newName rest

mutual
  /-- Rewrite all references to `oldName` → `newName` inside a `PreDecl` (and optionally
  rename its own declaration name when `renameSelf = true`). -/
  def renamePreDecl (oldName newName : String) (renameSelf : Bool) : PreDecl → PreDecl
    | .defn k nm us bs rt? bd attrs =>
      let nm' := if renameSelf && strEq nm oldName then newName else nm
      .defn k nm' us (renameBinders oldName newName bs)
        (renameOptExpr oldName newName rt?) (renamePreExpr oldName newName bd) attrs
    | .axio nm us bs rt attrs =>
      let nm' := if renameSelf && strEq nm oldName then newName else nm
      .axio nm' us (renameBinders oldName newName bs)
        (renamePreExpr oldName newName rt) attrs
    | .induct k nm us ps rt? cs attrs =>
      let nm' := if renameSelf && strEq nm oldName then newName else nm
      .induct k nm' us (renameBinders oldName newName ps)
        (renameOptExpr oldName newName rt?) (renamePreCtors oldName newName cs) attrs
    | .mutual ds => .mutual (renamePreDecls oldName newName renameSelf ds)

  def renamePreDecls (oldName newName : String) (renameSelf : Bool) : List PreDecl → List PreDecl
    | [] => []
    | d :: rest =>
      renamePreDecl oldName newName renameSelf d ::
      renamePreDecls oldName newName renameSelf rest
end

/-! ## 3. JJ-Like Semantic VCS Data Model (All Live Typed Ix ADTs) -/

/-- Value bound to a qualified declaration name inside a `SemTree`.
First-class `conflict` values record genuine 3-way semantic divergence without ever
blocking `rebase`, `merge`, or `edit`. -/
inductive TreeValue where
  | resolved (declHash : Hash256)
  | conflict (base : Option Hash256) (sides : List Hash256)

/-- One entry in a canonical lexicographically sorted `SemTree`. -/
structure SemTreeEntry where
  name : String
  val  : TreeValue

/-- Immutable JJ-style commit separating content-addressed `commitId` from stable `changeId`. -/
structure Commit where
  commitId     : Hash256
  changeId     : Hash256
  parents      : List Hash256
  treeHash     : Hash256
  description  : String
  author       : String
  seq          : UInt64
  predecessors : List Hash256

/-- Named workspace whose working copy IS a commit (`wcCommitId`). -/
structure Workspace where
  name       : String
  wcCommitId : Hash256

/-- Movable named branch pointer (auto-advanced on rewrite/rebase). -/
structure Bookmark where
  name     : String
  commitId : Hash256

/-- Append-only JJ operation-log entry capturing `(workspaces, bookmarks)` for instant `undo`. -/
structure OpEntry where
  opId        : Hash256
  seq         : UInt64
  description : String
  workspaces  : List Workspace
  bookmarks   : List Bookmark

/-- Semantic per-definition diff classification (zero line noise, α-invariant). -/
inductive DiffKind where
  | added      (newHash : Hash256)
  | removed    (oldHash : Hash256)
  | modified   (oldHash newHash : Hash256)
  | conflicted (sides : List Hash256)

structure SemDiffEntry where
  name : String
  kind : DiffKind

/-- Summary metadata returned by `status`. -/
structure WorkspaceStatus where
  wsName        : String
  commitId      : Hash256
  changeId      : Hash256
  treeHash      : Hash256
  description   : String
  declCount     : UInt64
  conflictCount : UInt64
  changes       : List SemDiffEntry

/-- Content-addressed `PreDecl` record inside `IxStoreRepo`. -/
structure DeclStoreEntry where
  declHash : Hash256
  decl     : PreDecl

/-- Content-addressed `SemTree` record inside `IxStoreRepo`. -/
structure TreeStoreEntry where
  treeHash : Hash256
  entries  : List SemTreeEntry

/-- Complete live typed persistent repository state held natively by the `IxStore` SIP. -/
structure IxStoreRepo where
  decls      : List DeclStoreEntry
  trees      : List TreeStoreEntry
  commits    : List Commit
  workspaces : List Workspace
  bookmarks  : List Bookmark
  oplog      : List OpEntry
  nextSeq    : UInt64

/-! ## 4. Canonical Equality, Sorting & Content Hashing of VCS Objects -/

def hashListEq : List Hash256 → List Hash256 → Bool
  | [], [] => true
  | a :: xs, b :: ys => if Hash256.eq a b then hashListEq xs ys else false
  | _, _ => false

def optHashEq : Option Hash256 → Option Hash256 → Bool
  | none, none => true
  | some a, some b => Hash256.eq a b
  | _, _ => false

def treeValueEq : TreeValue → TreeValue → Bool
  | .resolved a, .resolved b => Hash256.eq a b
  | .conflict b1 s1, .conflict b2 s2 => optHashEq b1 b2 && hashListEq s1 s2
  | _, _ => false

def optTreeValueEq : Option TreeValue → Option TreeValue → Bool
  | none, none => true
  | some a, some b => treeValueEq a b
  | _, _ => false

def hashInList (h : Hash256) : List Hash256 → Bool
  | [] => false
  | x :: rest => if Hash256.eq x h then true else hashInList h rest

def insertSortedUniqueHash (h : Hash256) : List Hash256 → List Hash256
  | [] => [h]
  | x :: rest =>
    if Hash256.eq h x then x :: rest
    else if hashLt h x then h :: x :: rest
    else x :: insertSortedUniqueHash h rest

def dedupSortHashesGo (acc : List Hash256) : List Hash256 → List Hash256
  | [] => acc
  | h :: rest => dedupSortHashesGo (insertSortedUniqueHash h acc) rest

def dedupSortHashes (hs : List Hash256) : List Hash256 :=
  dedupSortHashesGo [] hs

def encHashListItems : List Hash256 → List UInt8
  | [] => []
  | h :: rest => listApp (encHash256LEFast h) (encHashListItems rest)

def encHashListFast (hs : List Hash256) : List UInt8 :=
  listApp (encU64Leb (listLenU64 hs)) (encHashListItems hs)

def encOptHashFast : Option Hash256 → List UInt8
  | none => [0]
  | some h => 1 :: encHash256LEFast h

def encTreeValueFast : TreeValue → List UInt8
  | .resolved h => 0 :: encHash256LEFast h
  | .conflict base sides => 1 :: listApp (encOptHashFast base) (encHashListFast sides)

def encSemTreeItems : List SemTreeEntry → List UInt8
  | [] => []
  | e :: rest =>
    listApp (encStringFast e.name) (listApp (encTreeValueFast e.val) (encSemTreeItems rest))

/-- Canonical BLAKE3-256 content hash of a sorted `SemTree` (`"IXTR"\x01` domain tag). -/
def hashSemTree (entries : List SemTreeEntry) : Hash256 :=
  blake3Bytes
    (0x49 :: 0x58 :: 0x54 :: 0x52 :: 0x01 ::
      listApp (encU64Leb (listLenU64 entries)) (encSemTreeItems entries))

/-- Canonical BLAKE3-256 commit content hash (`"IXCM"\x01` domain tag). -/
def computeCommitId (changeId : Hash256) (parents : List Hash256) (treeHash : Hash256)
    (description author : String) (seq : UInt64) (predecessors : List Hash256) : Hash256 :=
  blake3Bytes
    (0x49 :: 0x58 :: 0x43 :: 0x4D :: 0x01 ::
      listApp (encHash256LEFast changeId)
        (listApp (encHashListFast parents)
          (listApp (encHash256LEFast treeHash)
            (listApp (encStringFast description)
              (listApp (encStringFast author)
                (listApp (encU64Leb seq) (encHashListFast predecessors)))))))

/-- Deterministic fresh `changeId` derived from `(seq, saltTag)` (`"IXCH"\x01`). -/
def freshChangeId (seq : UInt64) (salt : String) : Hash256 :=
  blake3Bytes (0x49 :: 0x58 :: 0x43 :: 0x48 :: 0x01 :: listApp (encU64Leb seq) (encStringFast salt))

def encWorkspacesItems : List Workspace → List UInt8
  | [] => []
  | w :: rest =>
    listApp (encStringFast w.name) (listApp (encHash256LEFast w.wcCommitId) (encWorkspacesItems rest))

def encBookmarksItems : List Bookmark → List UInt8
  | [] => []
  | b :: rest =>
    listApp (encStringFast b.name) (listApp (encHash256LEFast b.commitId) (encBookmarksItems rest))

/-- Canonical BLAKE3-256 operation-log ID (`"IXOP"\x01`). -/
def computeOpId (seq : UInt64) (desc : String) (ws : List Workspace) (bms : List Bookmark) : Hash256 :=
  blake3Bytes
    (0x49 :: 0x58 :: 0x4F :: 0x50 :: 0x01 ::
      listApp (encU64Leb seq)
        (listApp (encStringFast desc)
          (listApp (encU64Leb (listLenU64 ws))
            (listApp (encWorkspacesItems ws)
              (listApp (encU64Leb (listLenU64 bms)) (encBookmarksItems bms))))))

/-! ## 5. Sorted `SemTree` Operations & 3-Way Semantic Merge (`mergeSemTrees`) -/

def treeLookup (entries : List SemTreeEntry) (name : String) : Option TreeValue :=
  match entries with
  | [] => none
  | e :: rest =>
    if strEq e.name name then some e.val
    else treeLookup rest name

def treeSet (entries : List SemTreeEntry) (name : String) (val : TreeValue) : List SemTreeEntry :=
  match entries with
  | [] => [{ name := name, val := val }]
  | e :: rest =>
    if strEq name e.name then { name := name, val := val } :: rest
    else if strLt name e.name then { name := name, val := val } :: e :: rest
    else e :: treeSet rest name val

def treeRemove (entries : List SemTreeEntry) (name : String) : List SemTreeEntry :=
  match entries with
  | [] => []
  | e :: rest =>
    if strEq name e.name then rest
    else e :: treeRemove rest name

def treeConflicts : List SemTreeEntry → List SemTreeEntry
  | [] => []
  | e :: rest =>
    match e.val with
    | .conflict _ _ => e :: treeConflicts rest
    | .resolved _ => treeConflicts rest

def collectSidesFromOptVal : Option TreeValue → List Hash256
  | none => []
  | some (.resolved h) => [h]
  | some (.conflict _ ss) => ss

def baseHashOfOptVal : Option TreeValue → Option Hash256
  | some (.resolved h) => some h
  | some (.conflict b _) => b
  | none => none

/-- Exact 3-way per-definition semantic merge:
- `left == right` (including identical or α-equivalent `declHash`es, or both deleted!) → `left` (no conflict!)
- `left == base` → `right` (only right changed → clean fast-forward!)
- `right == base` → `left` (only left changed → clean fast-forward!)
- Otherwise (divergent hashes or modify-vs-delete) → first-class `TreeValue.conflict` with
  sorted deduplicated sides! -/
def mergeTreeValue (base left right : Option TreeValue) : Option TreeValue :=
  if optTreeValueEq left right then
    left
  else if optTreeValueEq left base then
    right
  else if optTreeValueEq right base then
    left
  else
    let sides := dedupSortHashes (listApp (collectSidesFromOptVal left) (collectSidesFromOptVal right))
    some (.conflict (baseHashOfOptVal base) sides)

def collectAllNamesGo (acc : List String) : List SemTreeEntry → List String
  | [] => acc
  | e :: rest => collectAllNamesGo (insertSortedUniqueStr e.name acc) rest

def mergeSemTreesByNames (base left right : List SemTreeEntry) : List String → List SemTreeEntry
  | [] => []
  | nm :: rest =>
    let tail := mergeSemTreesByNames base left right rest
    match mergeTreeValue (treeLookup base nm) (treeLookup left nm) (treeLookup right nm) with
    | none => tail
    | some v => { name := nm, val := v } :: tail

/-- 3-way semantic merge of two `SemTree`s relative to a common `base` `SemTree`.
Output is guaranteed canonically sorted by declaration name with zero duplicate names. -/
def mergeSemTrees (base left right : List SemTreeEntry) : List SemTreeEntry :=
  let names := collectAllNamesGo (collectAllNamesGo (collectAllNamesGo [] base) left) right
  mergeSemTreesByNames base left right names

/-- Semantic per-definition diff from `oldTree` to `newTree`. -/
def diffSemTreesByNames (oldTree newTree : List SemTreeEntry) : List String → List SemDiffEntry
  | [] => []
  | nm :: rest =>
    let tail := diffSemTreesByNames oldTree newTree rest
    let ov := treeLookup oldTree nm
    let nv := treeLookup newTree nm
    if optTreeValueEq ov nv then tail
    else
      match ov, nv with
      | none, none => tail
      | none, some (.resolved nh) => { name := nm, kind := .added nh } :: tail
      | none, some (.conflict _ ss) => { name := nm, kind := .conflicted ss } :: tail
      | some (.resolved oh), none => { name := nm, kind := .removed oh } :: tail
      | some (.conflict _ _), none => { name := nm, kind := .removed (Hash256.mk8 0 0 0 0 0 0 0 0) } :: tail
      | some (.resolved oh), some (.resolved nh) => { name := nm, kind := .modified oh nh } :: tail
      | _, some (.conflict _ ss) => { name := nm, kind := .conflicted ss } :: tail
      | some (.conflict _ _), some (.resolved nh) => { name := nm, kind := .added nh } :: tail

def diffSemTrees (oldTree newTree : List SemTreeEntry) : List SemDiffEntry :=
  let names := collectAllNamesGo (collectAllNamesGo [] oldTree) newTree
  diffSemTreesByNames oldTree newTree names

/-! ## 6. Repository Lookup, Insertion & Initialization -/

def findDeclByHash (decls : List DeclStoreEntry) (h : Hash256) : Option PreDecl :=
  match decls with
  | [] => none
  | e :: rest => if Hash256.eq e.declHash h then some e.decl else findDeclByHash rest h

def insertDeclStore (decls : List DeclStoreEntry) (h : Hash256) (d : PreDecl) :
    List DeclStoreEntry :=
  match findDeclByHash decls h with
  | some _ => decls
  | none => { declHash := h, decl := d } :: decls

def findTreeByHash (trees : List TreeStoreEntry) (h : Hash256) : Option (List SemTreeEntry) :=
  match trees with
  | [] => none
  | e :: rest => if Hash256.eq e.treeHash h then some e.entries else findTreeByHash rest h

def insertTreeStore (trees : List TreeStoreEntry) (h : Hash256) (entries : List SemTreeEntry) :
    List TreeStoreEntry :=
  match findTreeByHash trees h with
  | some _ => trees
  | none => { treeHash := h, entries := entries } :: trees

def findCommitById (commits : List Commit) (cid : Hash256) : Option Commit :=
  match commits with
  | [] => none
  | c :: rest => if Hash256.eq c.commitId cid then some c else findCommitById rest cid

def findWorkspace (ws : List Workspace) (name : String) : Option Workspace :=
  match ws with
  | [] => none
  | w :: rest => if strEq w.name name then some w else findWorkspace rest name

def upsertWorkspace (ws : List Workspace) (name : String) (cid : Hash256) : List Workspace :=
  match ws with
  | [] => [{ name := name, wcCommitId := cid }]
  | w :: rest =>
    if strEq w.name name then { name := name, wcCommitId := cid } :: rest
    else w :: upsertWorkspace rest name cid

def findBookmark (bms : List Bookmark) (name : String) : Option Bookmark :=
  match bms with
  | [] => none
  | b :: rest => if strEq b.name name then some b else findBookmark rest name

def upsertBookmark (bms : List Bookmark) (name : String) (cid : Hash256) : List Bookmark :=
  match bms with
  | [] => [{ name := name, commitId := cid }]
  | b :: rest =>
    if strEq b.name name then { name := name, commitId := cid } :: rest
    else b :: upsertBookmark rest name cid

def removeBookmark (bms : List Bookmark) (name : String) : List Bookmark :=
  match bms with
  | [] => []
  | b :: rest => if strEq b.name name then rest else b :: removeBookmark rest name

/-- Immutable empty root commit (analogous to Jujutsu's `zzzzzzzz` root commit). -/
def emptyTreeHash : Hash256 := hashSemTree []

def rootChangeId : Hash256 := freshChangeId 0 "root"

def rootCommit : Commit :=
  let cid := computeCommitId rootChangeId [] emptyTreeHash "(root)" "ixos" 0 []
  { commitId := cid, changeId := rootChangeId, parents := [], treeHash := emptyTreeHash
    description := "(root)", author := "ixos", seq := 0, predecessors := [] }

/-- Initialize a brand-new `IxStoreRepo` containing the immutable `rootCommit`, an initial
empty working-copy commit for workspace `"default"`, and initial Operation Log entry `#0`. -/
def initRepo : IxStoreRepo :=
  let wcCh := freshChangeId 1 "default-wc"
  let wcId := computeCommitId wcCh [rootCommit.commitId] emptyTreeHash "" "ixos" 1 []
  let wcCommit : Commit :=
    { commitId := wcId, changeId := wcCh, parents := [rootCommit.commitId]
      treeHash := emptyTreeHash, description := "", author := "ixos", seq := 1, predecessors := [] }
  let ws := [{ name := "default", wcCommitId := wcId }]
  let op0Id := computeOpId 0 "init repo" ws []
  let op0 : OpEntry :=
    { opId := op0Id, seq := 0, description := "init repo", workspaces := ws, bookmarks := [] }
  { decls := []
    trees := [{ treeHash := emptyTreeHash, entries := [] }]
    commits := [wcCommit, rootCommit]
    workspaces := ws
    bookmarks := []
    oplog := [op0]
    nextSeq := 2 }

def recordOp (repo : IxStoreRepo) (desc : String) : IxStoreRepo :=
  let opSeq := listLenU64 repo.oplog
  let opId := computeOpId opSeq desc repo.workspaces repo.bookmarks
  let entry : OpEntry :=
    { opId := opId, seq := opSeq, description := desc
      workspaces := repo.workspaces, bookmarks := repo.bookmarks }
  { repo with oplog := entry :: repo.oplog }

/-! ## 7. Automatic Topological Descendant Rebasing (`autoRebaseDescendants`) -/

def lookupRewrite (rewrites : List (Hash256 × Hash256)) (cid : Hash256) : Hash256 :=
  match rewrites with
  | [] => cid
  | (o, n) :: rest => if Hash256.eq o cid then n else lookupRewrite rest cid

def hasRewrittenParent (rewrites : List (Hash256 × Hash256)) : List Hash256 → Bool
  | [] => false
  | p :: rest =>
    if !Hash256.eq (lookupRewrite rewrites p) p then true
    else hasRewrittenParent rewrites rest

def remapParents (rewrites : List (Hash256 × Hash256)) : List Hash256 → List Hash256
  | [] => []
  | p :: rest => lookupRewrite rewrites p :: remapParents rewrites rest

def insertCommitBySeqAsc (c : Commit) : List Commit → List Commit
  | [] => [c]
  | x :: rest =>
    if u64LtFull c.seq x.seq then c :: x :: rest
    else x :: insertCommitBySeqAsc c rest

def sortCommitsBySeqAscGo (acc : List Commit) : List Commit → List Commit
  | [] => acc
  | c :: rest => sortCommitsBySeqAscGo (insertCommitBySeqAsc c acc) rest

def treeOfCommitId (repo : IxStoreRepo) (cid : Hash256) : List SemTreeEntry :=
  match findCommitById repo.commits cid with
  | none => []
  | some c => (findTreeByHash repo.trees c.treeHash).getD []

/-- Collect bounded ancestor commit IDs (BFS-style with `UInt64` fuel, zero `NatLib`). -/
def collectAncestorsGo (repo : IxStoreRepo) (fuel : UInt64)
    (queue : List Hash256) (seen : List Hash256) : List Hash256 :=
  match _h : fuel.toNat with
  | 0 => seen
  | _ + 1 =>
    match queue with
    | [] => seen
    | cid :: rest =>
      if hashInList cid seen then
        collectAncestorsGo repo (fuel - 1) rest seen
      else
        let ps := match findCommitById repo.commits cid with
          | some c => c.parents
          | none => []
        collectAncestorsGo repo (fuel - 1) (listApp rest ps) (cid :: seen)
termination_by fuel.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

/-- Find the nearest common ancestor of `p2` appearing in `ancs1` (bounded BFS, zero `NatLib`). -/
def findFirstCommonAncGo (repo : IxStoreRepo) (ancs1 : List Hash256) (fuel : UInt64)
    (queue : List Hash256) (seen : List Hash256) : Option Hash256 :=
  match _h : fuel.toNat with
  | 0 => none
  | _ + 1 =>
    match queue with
    | [] => none
    | cid :: rest =>
      if hashInList cid ancs1 then some cid
      else if hashInList cid seen then
        findFirstCommonAncGo repo ancs1 (fuel - 1) rest seen
      else
        let ps := match findCommitById repo.commits cid with
          | some c => c.parents
          | none => []
        findFirstCommonAncGo repo ancs1 (fuel - 1) (listApp rest ps) (cid :: seen)
termination_by fuel.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

/-- Compute the Lowest Common Ancestor `SemTree` of two commits `p1` and `p2`. -/
def lcaTreeOf (repo : IxStoreRepo) (p1 p2 : Hash256) : List SemTreeEntry :=
  let ancs1 := collectAncestorsGo repo 128 [p1] []
  match findFirstCommonAncGo repo ancs1 128 [p2] [] with
  | some lcaCid => treeOfCommitId repo lcaCid
  | none => []

/-- Compute the combined parent tree for a commit (handles 0, 1, or multi-parent semantic
merges via true LCA 3-way `mergeSemTrees`). -/
def combinedParentsTree (repo : IxStoreRepo) : List Hash256 → List SemTreeEntry
  | [] => []
  | [p] => treeOfCommitId repo p
  | p1 :: p2 :: rest =>
    let base := lcaTreeOf repo p1 p2
    let m12 := mergeSemTrees base (treeOfCommitId repo p1) (treeOfCommitId repo p2)
    let rec foldRest (acc : List SemTreeEntry) : List Hash256 → List SemTreeEntry
      | [] => acc
      | px :: r => foldRest (mergeSemTrees base acc (treeOfCommitId repo px)) r
    foldRest m12 rest

def remapWorkspaces (rewrites : List (Hash256 × Hash256)) : List Workspace → List Workspace
  | [] => []
  | w :: rest =>
    { name := w.name, wcCommitId := lookupRewrite rewrites w.wcCommitId } ::
    remapWorkspaces rewrites rest

def remapBookmarks (rewrites : List (Hash256 × Hash256)) : List Bookmark → List Bookmark
  | [] => []
  | b :: rest =>
    { name := b.name, commitId := lookupRewrite rewrites b.commitId } ::
    remapBookmarks rewrites rest

/-- Single topological pass rebasing every descendant commit whose parent was rewritten.
Because every child commit has strictly greater `seq` than all of its parents, ascending
`seq` order visits parents strictly before children. -/
def rebasePassGo (repo : IxStoreRepo) (rewrites : List (Hash256 × Hash256)) :
    List Commit → IxStoreRepo × List (Hash256 × Hash256)
  | [] => (repo, rewrites)
  | c :: rest =>
    if !hasRewrittenParent rewrites c.parents then
      rebasePassGo repo rewrites rest
    else
      let newParents := remapParents rewrites c.parents
      let oldParentTree := combinedParentsTree repo c.parents
      let newParentTree := combinedParentsTree repo newParents
      let myTree := treeOfCommitId repo c.commitId
      let rebasedTree := mergeSemTrees oldParentTree newParentTree myTree
      let rebasedTreeHash := hashSemTree rebasedTree
      let seq := repo.nextSeq
      let preds := c.commitId :: c.predecessors
      let newCid := computeCommitId c.changeId newParents rebasedTreeHash
        c.description c.author seq preds
      let newCommit : Commit :=
        { commitId := newCid, changeId := c.changeId, parents := newParents
          treeHash := rebasedTreeHash, description := c.description, author := c.author
          seq := seq, predecessors := preds }
      let repo' : IxStoreRepo :=
        { repo with
          trees := insertTreeStore repo.trees rebasedTreeHash rebasedTree
          commits := newCommit :: repo.commits
          nextSeq := seq + 1 }
      let rewrites' := (c.commitId, newCid) :: rewrites
      rebasePassGo repo' rewrites' rest

/-- Rewrite `oldId ↦ newId`, automatically rebasing all descendants in topological order
and updating every workspace & bookmark pointing to any rewritten commit. -/
def applyRewriteAndAutoRebase (repo : IxStoreRepo) (oldId newId : Hash256) : IxStoreRepo :=
  let ordered := sortCommitsBySeqAscGo [] repo.commits
  let (repo1, rewrites) := rebasePassGo repo [(oldId, newId)] ordered
  { repo1 with
    workspaces := remapWorkspaces rewrites repo1.workspaces
    bookmarks := remapBookmarks rewrites repo1.bookmarks }

/-! ## 8. High-Level JJ-Like Semantic VCS Operations -/

/-- Helper: amend commit `oldCommit` in-place (preserving `changeId`, appending `oldCommit.commitId`
to `predecessors`), automatically rebasing all descendants and recording an `OpEntry`. -/
def amendCommitTree (repo : IxStoreRepo) (oldCommit : Commit) (newTree : List SemTreeEntry)
    (newDesc : String) (opDesc : String) : IxStoreRepo × Commit :=
  let newTreeHash := hashSemTree newTree
  let seq := repo.nextSeq
  let preds := oldCommit.commitId :: oldCommit.predecessors
  let newCid := computeCommitId oldCommit.changeId oldCommit.parents newTreeHash
    newDesc oldCommit.author seq preds
  let newCommit : Commit :=
    { commitId := newCid, changeId := oldCommit.changeId, parents := oldCommit.parents
      treeHash := newTreeHash, description := newDesc, author := oldCommit.author
      seq := seq, predecessors := preds }
  let repo1 : IxStoreRepo :=
    { repo with
      trees := insertTreeStore repo.trees newTreeHash newTree
      commits := newCommit :: repo.commits
      nextSeq := seq + 1 }
  let repo2 := applyRewriteAndAutoRebase repo1 oldCommit.commitId newCid
  (recordOp repo2 opDesc, newCommit)

/-- Put (add or update) a `PreDecl` in workspace `wsName`'s working-copy commit.
- α-normalizes & deduplicates via `hashPreDeclFast`: if `wsName` already binds `declName`
  to the exact same α-invariant `declHash`, returns `(repo, currentCommit, declHash, false)`
  without creating a redundant commit!
- Otherwise amends the workspace commit (preserving `changeId`) and auto-rebases descendants. -/
def putDeclOp (repo : IxStoreRepo) (wsName : String) (decl : PreDecl) :
    Except UInt64 (IxStoreRepo × Commit × Hash256 × Bool) :=
  let dName := preDeclName decl
  if strEq dName "" then Except.error errInval
  else
    match findWorkspace repo.workspaces wsName with
    | none => Except.error errNoEnt
    | some ws =>
      match findCommitById repo.commits ws.wcCommitId with
      | none => Except.error errNoEnt
      | some wc =>
        if Hash256.eq wc.commitId rootCommit.commitId then Except.error errAcces
        else
          let dh := hashPreDeclFast decl
          let curTree := treeOfCommitId repo wc.commitId
          match treeLookup curTree dName with
          | some (.resolved existingH) =>
            if Hash256.eq existingH dh then
              let repo' := { repo with decls := insertDeclStore repo.decls dh decl }
              Except.ok (repo', wc, dh, false)
            else
              let repo0 := { repo with decls := insertDeclStore repo.decls dh decl }
              let newTree := treeSet curTree dName (.resolved dh)
              let (repo', newCommit) := amendCommitTree repo0 wc newTree wc.description "putDecl"
              Except.ok (repo', newCommit, dh, true)
          | _ =>
            let repo0 := { repo with decls := insertDeclStore repo.decls dh decl }
            let newTree := treeSet curTree dName (.resolved dh)
            let (repo', newCommit) := amendCommitTree repo0 wc newTree wc.description "putDecl"
            Except.ok (repo', newCommit, dh, true)

/-- Delete a declaration by name from workspace `wsName`'s working-copy commit and
auto-rebase descendants. -/
def deleteDeclOp (repo : IxStoreRepo) (wsName declName : String) :
    Except UInt64 (IxStoreRepo × Commit) :=
  match findWorkspace repo.workspaces wsName with
  | none => Except.error errNoEnt
  | some ws =>
    match findCommitById repo.commits ws.wcCommitId with
    | none => Except.error errNoEnt
    | some wc =>
      if Hash256.eq wc.commitId rootCommit.commitId then Except.error errAcces
      else
        let curTree := treeOfCommitId repo wc.commitId
        match treeLookup curTree declName with
        | none => Except.error errNoEnt
        | some _ =>
          let newTree := treeRemove curTree declName
          let (repo', newCommit) := amendCommitTree repo wc newTree wc.description "deleteDecl"
          Except.ok (repo', newCommit)

/-- Resolve a first-class per-definition conflict in workspace `wsName` by supplying the
resolved `PreDecl`, amending the working-copy commit and auto-rebasing descendants. -/
def resolveConflictOp (repo : IxStoreRepo) (wsName : String) (resolvedDecl : PreDecl) :
    Except UInt64 (IxStoreRepo × Commit × Hash256) :=
  let dName := preDeclName resolvedDecl
  if strEq dName "" then Except.error errInval
  else
    match findWorkspace repo.workspaces wsName with
    | none => Except.error errNoEnt
    | some ws =>
      match findCommitById repo.commits ws.wcCommitId with
      | none => Except.error errNoEnt
      | some wc =>
        let curTree := treeOfCommitId repo wc.commitId
        match treeLookup curTree dName with
        | some (.conflict _ _) =>
          let dh := hashPreDeclFast resolvedDecl
          let repo0 := { repo with decls := insertDeclStore repo.decls dh resolvedDecl }
          let newTree := treeSet curTree dName (.resolved dh)
          let (repo', newCommit) := amendCommitTree repo0 wc newTree wc.description "resolveConflict"
          Except.ok (repo', newCommit, dh)
        | _ => Except.error errInval

/-- Rewrite `oldName → newName` across all entries in `curTree`, returning updated `(decls, tree, rewrittenCount)`. -/
def cascadeRenameTreeGo (oldName newName : String) (decls : List DeclStoreEntry)
    (accTree : List SemTreeEntry) (count : UInt64) :
    List SemTreeEntry → List DeclStoreEntry × List SemTreeEntry × UInt64
  | [] => (decls, accTree, count)
  | e :: rest =>
    match e.val with
    | .conflict b ss =>
      let nm' := if strEq e.name oldName then newName else e.name
      cascadeRenameTreeGo oldName newName decls (treeSet accTree nm' (.conflict b ss)) count rest
    | .resolved h =>
      match findDeclByHash decls h with
      | none =>
        let nm' := if strEq e.name oldName then newName else e.name
        cascadeRenameTreeGo oldName newName decls (treeSet accTree nm' (.resolved h)) count rest
      | some d =>
        let isTarget := strEq e.name oldName
        let deps := extractPreDeclDeps d
        if isTarget || strInList oldName deps then
          let d' := renamePreDecl oldName newName isTarget d
          let h' := hashPreDeclFast d'
          let decls' := insertDeclStore decls h' d'
          let nm' := if isTarget then newName else e.name
          cascadeRenameTreeGo oldName newName decls'
            (treeSet accTree nm' (.resolved h')) (count + 1) rest
        else
          cascadeRenameTreeGo oldName newName decls
            (treeSet accTree e.name (.resolved h)) count rest

/-- **`ix-store`-style cascading semantic rename:** atomically renames `oldName → newName`
AND updates every dependent `PreDecl` in workspace `wsName`, amending the working-copy
commit and auto-rebasing descendants! Returns `(repo', newCommit, affectedDeclCount)`. -/
def cascadeRenameOp (repo : IxStoreRepo) (wsName oldName newName : String) :
    Except UInt64 (IxStoreRepo × Commit × UInt64) :=
  if strEq oldName "" || strEq newName "" || strEq oldName newName then
    Except.error errInval
  else
    match findWorkspace repo.workspaces wsName with
    | none => Except.error errNoEnt
    | some ws =>
      match findCommitById repo.commits ws.wcCommitId with
      | none => Except.error errNoEnt
      | some wc =>
        if Hash256.eq wc.commitId rootCommit.commitId then Except.error errAcces
        else
          let curTree := treeOfCommitId repo wc.commitId
          match treeLookup curTree oldName, treeLookup curTree newName with
          | none, _ => Except.error errNoEnt
          | _, some _ => Except.error errExist
          | some _, none =>
            let (decls', newTree, cnt) := cascadeRenameTreeGo oldName newName repo.decls [] 0 curTree
            let repo0 := { repo with decls := decls' }
            let (repo', newCommit) := amendCommitTree repo0 wc newTree wc.description "cascadeRename"
            Except.ok (repo', newCommit, cnt)

/-- Update the description of workspace `wsName`'s working-copy commit (`jj describe`),
preserving `changeId` and auto-rebasing descendants. -/
def describeOp (repo : IxStoreRepo) (wsName newDesc : String) :
    Except UInt64 (IxStoreRepo × Commit) :=
  match findWorkspace repo.workspaces wsName with
  | none => Except.error errNoEnt
  | some ws =>
    match findCommitById repo.commits ws.wcCommitId with
    | none => Except.error errNoEnt
    | some wc =>
      if Hash256.eq wc.commitId rootCommit.commitId then Except.error errAcces
      else
        let curTree := treeOfCommitId repo wc.commitId
        let (repo', newCommit) := amendCommitTree repo wc curTree newDesc "describe"
        Except.ok (repo', newCommit)

def allParentsExist (repo : IxStoreRepo) : List Hash256 → Bool
  | [] => false
  | [p] => (findCommitById repo.commits p).isSome
  | p :: rest => (findCommitById repo.commits p).isSome && allParentsExist repo rest

/-- Create a new JJ change (`jj new`) on top of `parents` (1 parent for normal/branching,
2+ parents for a **3-way semantic merge commit**!), pointing workspace `wsName` at it. -/
def newCommitOp (repo : IxStoreRepo) (wsName : String) (parents : List Hash256)
    (description : String) : Except UInt64 (IxStoreRepo × Commit) :=
  let resolvedParents : List Hash256 :=
    match parents with
    | [] =>
      match findWorkspace repo.workspaces wsName with
      | some ws => [ws.wcCommitId]
      | none => [rootCommit.commitId]
    | ps => ps
  if !allParentsExist repo resolvedParents then Except.error errNoEnt
  else
    let newTree := combinedParentsTree repo resolvedParents
    let newTreeHash := hashSemTree newTree
    let seq := repo.nextSeq
    let chId := freshChangeId seq wsName
    let cid := computeCommitId chId resolvedParents newTreeHash description "ixos" seq []
    let c : Commit :=
      { commitId := cid, changeId := chId, parents := resolvedParents
        treeHash := newTreeHash, description := description, author := "ixos"
        seq := seq, predecessors := [] }
    let repo1 : IxStoreRepo :=
      { repo with
        trees := insertTreeStore repo.trees newTreeHash newTree
        commits := c :: repo.commits
        workspaces := upsertWorkspace repo.workspaces wsName cid
        nextSeq := seq + 1 }
    Except.ok (recordOp repo1 "newCommit", c)

/-- Checkout commit `targetCommitId` into workspace `wsName` (`jj edit`), allowing in-place
editing with automatic descendant rebasing. -/
def editCommitOp (repo : IxStoreRepo) (wsName : String) (targetCommitId : Hash256) :
    Except UInt64 (IxStoreRepo × Commit) :=
  match findCommitById repo.commits targetCommitId with
  | none => Except.error errNoEnt
  | some c =>
    let repo1 := { repo with workspaces := upsertWorkspace repo.workspaces wsName c.commitId }
    Except.ok (recordOp repo1 "editCommit", c)

/-- Explicitly rebase `srcCommitId` (and all its descendants) onto `newParentId` (`jj rebase`),
preserving `changeId`s and recording any divergent definitions as first-class conflicts. -/
def rebaseCommitOp (repo : IxStoreRepo) (srcCommitId newParentId : Hash256) :
    Except UInt64 (IxStoreRepo × Commit) :=
  if Hash256.eq srcCommitId rootCommit.commitId then Except.error errAcces
  else
    match findCommitById repo.commits srcCommitId, findCommitById repo.commits newParentId with
    | some src, some _ =>
      let oldParentTree := combinedParentsTree repo src.parents
      let newParentTree := treeOfCommitId repo newParentId
      let srcTree := treeOfCommitId repo src.commitId
      let rebasedTree := mergeSemTrees oldParentTree newParentTree srcTree
      let rebasedTreeHash := hashSemTree rebasedTree
      let seq := repo.nextSeq
      let preds := src.commitId :: src.predecessors
      let newCid := computeCommitId src.changeId [newParentId] rebasedTreeHash
        src.description src.author seq preds
      let newCommit : Commit :=
        { commitId := newCid, changeId := src.changeId, parents := [newParentId]
          treeHash := rebasedTreeHash, description := src.description, author := src.author
          seq := seq, predecessors := preds }
      let repo1 : IxStoreRepo :=
        { repo with
          trees := insertTreeStore repo.trees rebasedTreeHash rebasedTree
          commits := newCommit :: repo.commits
          nextSeq := seq + 1 }
      let repo2 := applyRewriteAndAutoRebase repo1 src.commitId newCid
      Except.ok (recordOp repo2 "rebaseCommit", newCommit)
    | _, _ => Except.error errNoEnt

/-- Squash workspace `wsName`'s working-copy commit into its parent (`jj squash`),
auto-rebasing any other descendants and placing `wsName` on a fresh empty commit on top. -/
def squashOp (repo : IxStoreRepo) (wsName : String) :
    Except UInt64 (IxStoreRepo × Commit) :=
  match findWorkspace repo.workspaces wsName with
  | none => Except.error errNoEnt
  | some ws =>
    match findCommitById repo.commits ws.wcCommitId with
    | none => Except.error errNoEnt
    | some wc =>
      match wc.parents with
      | [pId] =>
        if Hash256.eq pId rootCommit.commitId then Except.error errAcces
        else
          match findCommitById repo.commits pId with
          | none => Except.error errNoEnt
          | some parent =>
            let wcTree := treeOfCommitId repo wc.commitId
            let mergedDesc :=
              if strEq wc.description "" then parent.description
              else if strEq parent.description "" then wc.description
              else strOfBytes (listApp (bytesOfStr parent.description) (10 :: bytesOfStr wc.description))
            let (repo1, newParent) := amendCommitTree repo parent wcTree mergedDesc "squash-parent"
            -- Create a fresh empty working-copy commit on top of `newParent`
            let seq := repo1.nextSeq
            let freshCh := freshChangeId seq wsName
            let freshId := computeCommitId freshCh [newParent.commitId] newParent.treeHash "" "ixos" seq []
            let freshWc : Commit :=
              { commitId := freshId, changeId := freshCh, parents := [newParent.commitId]
                treeHash := newParent.treeHash, description := "", author := "ixos"
                seq := seq, predecessors := [] }
            let repo2 : IxStoreRepo :=
              { repo1 with
                commits := freshWc :: repo1.commits
                workspaces := upsertWorkspace repo1.workspaces wsName freshId
                nextSeq := seq + 1 }
            Except.ok (recordOp repo2 "squash", freshWc)
      | _ => Except.error errInval

/-- Set or move a bookmark (`jj bookmark set`). -/
def setBookmarkOp (repo : IxStoreRepo) (bmName : String) (targetCid : Hash256) :
    Except UInt64 IxStoreRepo :=
  if strEq bmName "" then Except.error errInval
  else
    match findCommitById repo.commits targetCid with
    | none => Except.error errNoEnt
    | some _ =>
      let repo1 := { repo with bookmarks := upsertBookmark repo.bookmarks bmName targetCid }
      Except.ok (recordOp repo1 "setBookmark")

/-- Delete a bookmark (`jj bookmark delete`). -/
def deleteBookmarkOp (repo : IxStoreRepo) (bmName : String) : Except UInt64 IxStoreRepo :=
  match findBookmark repo.bookmarks bmName with
  | none => Except.error errNoEnt
  | some _ =>
    let repo1 := { repo with bookmarks := removeBookmark repo.bookmarks bmName }
    Except.ok (recordOp repo1 "deleteBookmark")

/-- **JJ Operation Log `undo`:** atomically restores `(workspaces, bookmarks)` to the
immediately preceding operation snapshot (and logs the undo itself so `undo` is undoable). -/
def undoOp (repo : IxStoreRepo) : Except UInt64 (IxStoreRepo × OpEntry) :=
  match repo.oplog with
  | _ :: prev :: _ =>
    let restoredRepo : IxStoreRepo :=
      { repo with workspaces := prev.workspaces, bookmarks := prev.bookmarks }
    let logged := recordOp restoredRepo "undo"
    match logged.oplog with
    | head :: _ => Except.ok (logged, head)
    | [] => Except.ok (logged, prev)
  | _ => Except.error errNoEnt

/-! ## 9. Semantic Queries, Reverse Dependencies & `PreModule` Export -/

/-- Resolve a commit's `PreDecl` bound to `declName`. Fails with `errExist` if conflicted,
`errNoEnt` if absent. -/
def getDeclAtCommit (repo : IxStoreRepo) (cid : Hash256) (declName : String) :
    Except UInt64 (Hash256 × PreDecl) :=
  let tree := treeOfCommitId repo cid
  match treeLookup tree declName with
  | none => Except.error errNoEnt
  | some (.conflict _ _) => Except.error errExist
  | some (.resolved h) =>
    match findDeclByHash repo.decls h with
    | none => Except.error errNoEnt
    | some d => Except.ok (h, d)

/-- Reverse dependency lookup: return all declaration names in commit `cid` that reference `targetName`. -/
def dependentsOfGo (repo : IxStoreRepo) (targetName : String) :
    List SemTreeEntry → List String
  | [] => []
  | e :: rest =>
    let tail := dependentsOfGo repo targetName rest
    match e.val with
    | .resolved h =>
      match findDeclByHash repo.decls h with
      | some d =>
        if !strEq e.name targetName && strInList targetName (extractPreDeclDeps d) then
          e.name :: tail
        else tail
      | none => tail
    | .conflict _ _ => tail

def dependentsOf (repo : IxStoreRepo) (cid : Hash256) (targetName : String) : List String :=
  dependentsOfGo repo targetName (treeOfCommitId repo cid)

/-- Compute full `WorkspaceStatus` for workspace `wsName`. -/
def workspaceStatus (repo : IxStoreRepo) (wsName : String) : Except UInt64 WorkspaceStatus :=
  match findWorkspace repo.workspaces wsName with
  | none => Except.error errNoEnt
  | some ws =>
    match findCommitById repo.commits ws.wcCommitId with
    | none => Except.error errNoEnt
    | some wc =>
      let curTree := treeOfCommitId repo wc.commitId
      let parentTree := combinedParentsTree repo wc.parents
      let diffs := diffSemTrees parentTree curTree
      let confs := treeConflicts curTree
      Except.ok
        { wsName := wsName
          commitId := wc.commitId
          changeId := wc.changeId
          treeHash := wc.treeHash
          description := wc.description
          declCount := listLenU64 curTree
          conflictCount := listLenU64 confs
          changes := diffs }

/-- Collect all resolved `PreDecl`s in `entries` as a `PreModule`. Fails with `errExist`
if any entry is an unresolved conflict. -/
def collectResolvedDeclsGo (repo : IxStoreRepo) :
    List SemTreeEntry → List PreDecl → Except UInt64 (List PreDecl)
  | [], revAcc => Except.ok (listRev revAcc)
  | e :: rest, revAcc =>
    match e.val with
    | .conflict _ _ => Except.error errExist
    | .resolved h =>
      match findDeclByHash repo.decls h with
      | none => Except.error errNoEnt
      | some d => collectResolvedDeclsGo repo rest (d :: revAcc)

/-- Export all declarations at commit `cid` as a typed `PreModule` (ready for
`lean-frontend-native --from-pre` or direct typed IPC). -/
def exportCommitModule (repo : IxStoreRepo) (cid : Hash256) : Except UInt64 PreModule :=
  match findCommitById repo.commits cid with
  | none => Except.error errNoEnt
  | some _ =>
    match collectResolvedDeclsGo repo (treeOfCommitId repo cid) [] with
    | Except.error e => Except.error e
    | Except.ok decls => Except.ok { imports := [], decls := decls }

/-! ## 10. Natural `ixFS` Relative Paths & Metadata Encoders (No Monolithic Packfile!) -/

/-- Natural `ixFS` path for a content-addressed `PreDecl`: `"decls/<hex64>.ixp"`. -/
def ixfsDeclPath (declHash : Hash256) : String :=
  strOfBytes (listApp (bytesOfStr "decls/") (listApp (hash256ToHexBytes declHash) (bytesOfStr ".ixp")))

/-- Natural `ixFS` path for a commit record: `"commits/<hex64>.ixc"`. -/
def ixfsCommitPath (commitId : Hash256) : String :=
  strOfBytes (listApp (bytesOfStr "commits/") (listApp (hash256ToHexBytes commitId) (bytesOfStr ".ixc")))

/-- Natural `ixFS` path for a workspace working-copy pointer: `"workspaces/<wsName>"`. -/
def ixfsWorkspacePath (wsName : String) : String :=
  strOfBytes (listApp (bytesOfStr "workspaces/") (bytesOfStr wsName))

/-- Natural `ixFS` path for a materialized compilable workspace module: `"views/<wsName>.ixp"`. -/
def ixfsViewPath (wsName : String) : String :=
  strOfBytes (listApp (bytesOfStr "views/") (listApp (bytesOfStr wsName) (bytesOfStr ".ixp")))

/-- Natural `ixFS` path for a bookmark pointer: `"bookmarks/<bmName>"`. -/
def ixfsBookmarkPath (bmName : String) : String :=
  strOfBytes (listApp (bytesOfStr "bookmarks/") (bytesOfStr bmName))

/-- Canonical commit metadata bytes stored at `commits/<hex64>.ixc` inside `ixFS`. -/
def encodeCommitRecord (c : Commit) : ByteArray :=
  byteArrayOfList
    (0x49 :: 0x58 :: 0x43 :: 0x4D :: 0x01 ::
      listApp (encHash256LEFast c.commitId)
        (listApp (encHash256LEFast c.changeId)
          (listApp (encHashListFast c.parents)
            (listApp (encHash256LEFast c.treeHash)
              (listApp (encStringFast c.description)
                (listApp (encStringFast c.author)
                  (listApp (encU64Leb c.seq) (encHashListFast c.predecessors))))))))

/-- Single-hash ASCII hex reference file (`<hex64>\n`, 65 bytes) for `bookmarks/` & `workspaces/`. -/
def encodeHashRefFile (h : Hash256) : ByteArray :=
  byteArrayOfList (listApp (hash256ToHexBytes h) [10])

/-! ## 11. Typed Cross-SIP Wire Protocol (`IxStoreReq` / `IxStoreResp`)

Zero nullary constructors so every IPC message is a uniform `IxCC` heap cell at slab
offset `640`, passing live typed `PreDecl`, `PreModule`, `Commit`, `SemTreeEntry`,
`SemDiffEntry`, and `OpEntry` ADTs directly across Monitor type-checked channels with
ZERO serialization between SIPs! -/

inductive IxStoreReq where
  | putDecl         (wsName : String) (decl : PreDecl)
  | deleteDecl      (wsName declName : String)
  | cascadeRename   (wsName oldName newName : String)
  | resolveConflict (wsName : String) (resolvedDecl : PreDecl)
  | newCommit       (wsName : String) (parents : List Hash256) (description : String)
  | describe        (wsName newDesc : String)
  | editCommit      (wsName : String) (targetCommitId : Hash256)
  | rebaseCommit    (srcCommitId newParentId : Hash256)
  | squash          (wsName : String)
  | setBookmark     (bmName : String) (targetCommitId : Hash256)
  | deleteBookmark  (bmName : String)
  | undo            (dummy : UInt64)
  | getDecl         (wsName declName : String)
  | getDeclAt       (commitId : Hash256) (declName : String)
  | status          (wsName : String)
  | listConflicts   (wsName : String)
  | dependents      (wsName declName : String)
  | diffCommits     (fromCid toCid : Hash256)
  | getBookmark     (bmName : String)
  | exportModule    (wsName : String)
  | materializeView (wsName : String)
  | quit            (code : UInt64)

inductive IxStoreResp where
  | okCommit  (commit : Commit) (declHash : Hash256) (changed : UInt64)
  | okDecl    (declHash : Hash256) (decl : PreDecl)
  | okStatus  (st : WorkspaceStatus)
  | okEntries (items : List SemTreeEntry)
  | okNames   (names : List String)
  | okDiff    (entries : List SemDiffEntry)
  | okModule  (commitId : Hash256) (mod : PreModule)
  | okOp      (op : OpEntry)
  | okUnit    (code : UInt64)
  | err       (errno : UInt64)

end IxOS.IxStoreCore
