import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.AgentM.Wire
import IxDE.AgentM.Grant
import IxDE.AgentM.Boundary
import IxDE.Store.Core
import IxDE.Store.WorkspaceRevision
import IxDE.Wiki.Wire

/-!
# `IxDE.Issues.Reviews` — Semantic Reviews (`E9 1A` `ReviewRecord`), Case A–D 3-Way Diff, PQ Signatures, & Candidate-Only Merge Invariant

Implements **IxDE 0.7 Gate G5** semantic code review & merge candidates with **ZERO JSON**:
1. **Exact `crates/ixde-git/src/reviews.rs` Wire Parity (`E9 1A` `reviewRecord`):**
   - `ReviewVerdict` (`0=Proposed .. 5=Closed`), `ReviewRecord` binary codec matching
     `crates/ixde-git/src/reviews.rs` **byte-for-byte**, enforcing production PQ signature
     headers (`F9 20` `SLH-DSA-BLAKE2b-256s`, `F9 21` `SLH-DSA-SHAKE-256s`, `F9 22` `ML-DSA-87`)
     and rejecting `F9 11` (`legacyAkitaCat1`) / `0xFF.*` dev tags fail-closed!
2. **Semantic 3-Way Diff over `IxDE.Store` (`WorkspaceRevision` `E9 0A`, Case A–D):**
   - Classifies `(baseTree, leftTree, rightTree)` using `IxDE.Store.mergeSemTrees` and
     `IxDE.Store.diffSemTrees` into exact IxVCS cases:
     * **Case A (`clean`)**: fast-forward, one-sided edit, or identical/α-equivalent change
     * **Case B (`disjoint`)**: both sides edited strictly disjoint declarations (0 conflicts!)
     * **Case C (`renameOnly`)**: pure α-invariant declaration rename(s) preserving the exact
       `64 B` `B2M16` `PreDecl` hash multiset (zero semantic body edits; `E8 23` compatible!)
     * **Case D (`conflict`)**: divergent edits yielding ≥ 1 first-class `TreeValue.conflict`!
3. **Candidate-Only Merge Invariant (NEVER Grants Authority!):**
   - Submitting or approving/merging a `ReviewRecord` (even with a valid PQ signature!) emits
     a `MergeCandidate` and NEVER modifies or expands `AgentM.Grant` (`review_never_grants_authority`).

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Issues.Reviews

open IxDE.AgentM
open IxDE.AgentM.Wire
open IxDE.AgentM.Boundary
open IxDE.Store
open IxDE.Wiki.Wire

/-! ## 1. `ReviewVerdict` & `ReviewRecord` (`E9 1A`, `crates/ixde-git/src/reviews.rs` Parity) -/

/-- Review disposition verdict matching `crates/ixde-git/src/reviews.rs::ReviewVerdict`. -/
inductive ReviewVerdict where
  | proposed       -- 0
  | comment        -- 1
  | requestChanges -- 2
  | approved       -- 3
  | merged         -- 4
  | closed         -- 5
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ReviewVerdict

def toU8 : ReviewVerdict → UInt8
  | .proposed       => 0
  | .comment        => 1
  | .requestChanges => 2
  | .approved       => 3
  | .merged         => 4
  | .closed         => 5

def ofU8? : UInt8 → Option ReviewVerdict
  | 0 => some .proposed
  | 1 => some .comment
  | 2 => some .requestChanges
  | 3 => some .approved
  | 4 => some .merged
  | 5 => some .closed
  | _ => none

def render : ReviewVerdict → String
  | .proposed       => "proposed"
  | .comment        => "comment"
  | .requestChanges => "request_changes"
  | .approved       => "approved"
  | .merged         => "merged"
  | .closed         => "closed"

theorem ofU8_toU8 (v : ReviewVerdict) : ofU8? v.toU8 = some v := by
  cases v <;> rfl

end ReviewVerdict

/-- One causal review record in `refs/ix/reviews/<128-hex>/ops` (`E9 1A`).
    Matches `crates/ixde-git/src/reviews.rs::ReviewRecord` byte-for-byte. -/
structure ReviewRecord where
  lamportTs          : UInt64
  reviewer           : String
  targetLane         : String
  baseRev            : GitOid
  candidateRev       : GitOid
  verdict            : ReviewVerdict
  summary            : String
  milestoneProofAddr : Option Address := none
  pqSignature        : Option ByteArray := none
  deriving Repr, Inhabited

namespace ReviewRecord

def beq (a b : ReviewRecord) : Bool :=
  a.lamportTs == b.lamportTs &&
  a.reviewer == b.reviewer &&
  a.targetLane == b.targetLane &&
  a.baseRev == b.baseRev &&
  a.candidateRev == b.candidateRev &&
  a.verdict == b.verdict &&
  a.summary == b.summary &&
  a.milestoneProofAddr == b.milestoneProofAddr &&
  (match a.pqSignature, b.pqSignature with
   | none, none => true
   | some x, some y => x.data == y.data
   | _, _ => false)

instance : BEq ReviewRecord := ⟨ReviewRecord.beq⟩

/-- Extract production `PqSigAlg`, wire `payloadOffset`, and exact canonical payload byte length
    via `Ix.TagRegistry.peekHeader` (`P1-19`, `P2-9`). -/
def extractPqSigHeaderInfo? (sigBytes : ByteArray) : Option (PqSigAlg × Nat × Nat) :=
  match Ix.TagRegistry.peekHeader sigBytes (allowTestOnly := false) with
  | .ok h =>
    match h.tag with
    | .slhDsaBlake2b256s => some (.slhDsaBlake2b256s, h.payloadOffset, 29792)
    | .slhDsaShake256s   => some (.slhDsaShake256s, h.payloadOffset, 29792)
    | .mlDsa87CoSig      => some (.mlDsa87CoSig, h.payloadOffset, 4627)
    | _                  => none
  | .error _ => none

/-- True iff `sigBytes` carries a production `F9 20/21/22` PQ signature header AND exact
    canonical payload length (`29792` B for `F9 20`/`F9 21`, `4627` B for `F9 22`, zero trailing
    garbage bytes, `P2-9`). -/
def isExactPqSignatureEnvelope (sigBytes : ByteArray) : Bool :=
  if !isPqSignatureHeader sigBytes then false
  else
    match extractPqSigHeaderInfo? sigBytes with
    | some (_, payloadOffset, exactPayloadLen) =>
      sigBytes.size == payloadOffset + exactPayloadLen
    | none => false

/-- Encode `ReviewRecord` into canonical binary `E9 1A` (`reviewRecord`) bytes (ZERO JSON).
    Fails closed if `pqSignature` does not carry an exact-length production `F9 20/21/22` envelope (`P2-9`)! -/
def encodeCanonical (r : ReviewRecord)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : Except String ByteArray :=
  let sigOk : Bool := match r.pqSignature with
    | none => true
    | some sig => isExactPqSignatureEnvelope sig
  if !sigOk then
    .error "reviewRecord: pqSignature must carry exact-length production F9 20/21/22 envelope"
  else
    let bs : List UInt8 :=
      encGitTagHeader .reviewRecord ver ++
        encU64LE r.lamportTs ++
        encGitStr r.reviewer ++
        encGitStr r.targetLane ++
        r.baseRev.encodeBytes ++
        r.candidateRev.encodeBytes ++
        [r.verdict.toU8] ++
        encGitStr r.summary ++
        encOpt encAddr64 r.milestoneProofAddr ++
        encOpt encGitBytes r.pqSignature
    .ok (ByteArray.mk bs.toArray)

/-- Fail-closed decoder for canonical binary `E9 1A` `ReviewRecord` bytes. -/
def decodeCanonical (bytes : ByteArray) : Except String ReviewRecord := do
  let body ← stripGitTagHeader .reviewRecord bytes
  let rec_ ← requireNoTrailing "reviewRecord" (do
    let (lamportTs, r1) ← decU64LE body
    let (reviewer, r2) ← decGitStr r1
    let (targetLane, r3) ← decGitStr r2
    let (baseRev, r4) ← GitOid.decodeBytes r3
    let (candidateRev, r5) ← GitOid.decodeBytes r4
    let (verdictB, r6) ← decU8 r5
    let verdict ← ReviewVerdict.ofU8? verdictB
    let (summary, r7) ← decGitStr r6
    let (milestoneProofAddr, r8) ← decOpt decAddr64 r7
    let (pqSignature, r9) ← decOpt decGitBytes r8
    return ({ lamportTs, reviewer, targetLane, baseRev, candidateRev,
              verdict, summary, milestoneProofAddr, pqSignature }, r9))
  if let some sig := rec_.pqSignature then
    if !isExactPqSignatureEnvelope sig then
      throw "reviewRecord: decoded pqSignature has invalid tag or non-canonical byte length"
  return rec_

/-- Canonical `64 B` `B2M16` content address of this `ReviewRecord`. -/
def recordHash (r : ReviewRecord) : Except String Address := do
  let bytes ← r.encodeCanonical
  return Address.b2m16Pure bytes

/-- Unsigned `64 B` `B2M16` signing digest covered by `pqSignature`
    (excludes `pqSignature` itself to prevent circular hashes per IxDE 0.7 §3.1!). -/
def signingDigest (r : ReviewRecord) : Address :=
  let payload : List UInt8 :=
    "IXDE-REVIEW-SIG-V6:".toUTF8.data.toList ++
    encU64LE r.lamportTs ++
    encGitStr r.reviewer ++
    encGitStr r.targetLane ++
    r.baseRev.encodeBytes ++
    r.candidateRev.encodeBytes ++
    [r.verdict.toU8] ++
    encGitStr r.summary ++
    encOpt encAddr64 r.milestoneProofAddr
  Address.b2m16Pure (ByteArray.mk payload.toArray)

/-- Extract production `PqSigAlg` from a `pqSignature` wire payload (`F9 20/21/22`). -/
def extractPqSigAlg? (sigBytes : ByteArray) : Option PqSigAlg :=
  (extractPqSigHeaderInfo? sigBytes).map Prod.fst

/-- Verify a `ReviewRecord`'s PQ signature fail-closed using `verifyPq` against `reviewerKeyAddr`:
    uses `TagRegistry.peekHeader`'s `payloadOffset` and enforces EXACT canonical PQ signature
    byte length (`29792` B for `F9 20`/`F9 21`, `4627` B for `F9 22`, zero trailing bytes, `P2-9`). -/
def verifyPqSignature (verifyPq : PqVerifier) (reviewerKeyAddr : Address)
    (r : ReviewRecord) : Except String Unit := do
  let some sig := r.pqSignature
    | throw "reviewRecord: missing PQ signature"
  let some (alg, payloadOffset, exactPayloadLen) := extractPqSigHeaderInfo? sig
    | throw "reviewRecord: pqSignature does not carry production F9 20/21/22 header"
  if sig.size != payloadOffset + exactPayloadLen then
    throw s!"reviewRecord: PQ signature payload length mismatch ({sig.size - payloadOffset} != {exactPayloadLen} bytes)"
  let rawSig := sig.extract payloadOffset sig.size
  if !verifyPq alg reviewerKeyAddr r.signingDigest rawSig then
    throw "reviewRecord: PQ signature verification failed"
  return ()

end ReviewRecord

/-! ## 2. Semantic 3-Way Diff over `IxDE.Store` (`WorkspaceRevision` `E9 0A`, Case A–D) -/

/-- Exact IxVCS 3-way semantic merge classification (Case A–D):
    - `clean` (Case A): fast-forward / one-sided or identical α-equivalent edit (0 conflicts)
    - `disjoint` (Case B): both sides edited disjoint declarations cleanly (0 conflicts)
    - `renameOnly` (Case C): pure α-invariant declaration rename preserving the exact `64 B`
      `B2M16` `PreDecl` hash multiset (zero semantic body edits; `E8 23` compatible!)
    - `conflict` (Case D): divergent non-α-equivalent edits yielding ≥ 1 `TreeValue.conflict`. -/
inductive SemanticMergeClass where
  | clean      -- Case A
  | disjoint   -- Case B
  | renameOnly -- Case C
  | conflict   -- Case D
  deriving BEq, DecidableEq, Repr, Inhabited

def SemanticMergeClass.render : SemanticMergeClass → String
  | .clean      => "CaseA:clean"
  | .disjoint   => "CaseB:disjoint"
  | .renameOnly => "CaseC:rename-only"
  | .conflict   => "CaseD:conflict"

/-- One detected pure α-invariant rename `(oldName → newName, declHash)`. -/
structure SemanticRenameEntry where
  oldName  : String
  newName  : String
  declHash : Address
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Complete semantic 3-way review diff computed over `IxDE.Store` (`WorkspaceRevision` `E9 0A`). -/
structure SemanticReviewDiff where
  baseRev       : WorkspaceRevision
  leftRev       : WorkspaceRevision
  rightRev      : WorkspaceRevision
  mergeClass    : SemanticMergeClass
  mergedTree    : List SemTreeEntry
  leftDiff      : List SemDiffEntry
  rightDiff     : List SemDiffEntry
  renames       : List SemanticRenameEntry
  conflictNames : List String
  deriving BEq, Repr, Inhabited

def isConflictEntry (e : SemTreeEntry) : Bool :=
  match e.val with
  | .conflict _ _ => true
  | .resolved _   => false

private def insertSortedAddrKeepDup (a : Address) : List Address → List Address
  | [] => [a]
  | x :: rest =>
    if IxDE.Wiki.Wire.addrLt a x then a :: x :: rest
    else x :: insertSortedAddrKeepDup a rest

private def resolvedHashMultiset (entries : List SemTreeEntry) : Option (List Address) :=
  entries.foldlM (fun acc e =>
    match e.val with
    | .resolved h => some (insertSortedAddrKeepDup h acc)
    | .conflict _ _ => none) []

/-- Detect pure α-invariant renames between `oldTree` and `newTree` (removed hash = added hash). -/
def detectPureRenames (oldTree newTree : List SemTreeEntry) : List SemanticRenameEntry :=
  let diffs := diffSemTrees oldTree newTree
  let removed : List (String × Address) := diffs.filterMap fun d =>
    match d.kind with | .removed oh => some (d.name, oh) | _ => none
  let added : List (String × Address) := diffs.filterMap fun d =>
    match d.kind with | .added nh => some (d.name, nh) | _ => none
  removed.filterMap fun (oldNm, oh) =>
    match added.find? (fun p => p.2 == oh && p.1 != oldNm) with
    | some (newNm, _) => some { oldName := oldNm, newName := newNm, declHash := oh }
    | none => none

/-- True iff `tree` differs from `base` strictly by pure α-invariant declaration renames
    (exact same `64 B` `B2M16` `PreDecl` hash multiset, at least one name changed). -/
def isPureRenamePair (base target : List SemTreeEntry) : Bool :=
  if base == target then false
  else
    match resolvedHashMultiset base, resolvedHashMultiset target with
    | some bh, some th => bh == th
    | _, _ => false

/-- Classify a 3-way semantic merge `(base, left, right)` into Case A–D using `IxDE.Store.mergeSemTrees`.
    - Case D (`conflict`): `mergeSemTrees base left right` has ≥ 1 `TreeValue.conflict`.
    - Case C (`renameOnly`): 0 conflicts AND at least one side is a pure α-invariant rename of
      `base` while the other side is either unchanged or also a pure rename!
    - Case A (`clean`): 0 conflicts AND (`left == base` ∨ `right == base` ∨ `left == right`).
    - Case B (`disjoint`): 0 conflicts AND both sides changed disjoint sets of declarations! -/
def classifySemanticMerge (base left right : List SemTreeEntry) : SemanticMergeClass :=
  let merged := mergeSemTrees base left right
  if merged.any isConflictEntry then
    .conflict
  else
    let leftRename := isPureRenamePair base left
    let rightRename := isPureRenamePair base right
    if (leftRename && (right == base || rightRename)) ||
       (rightRename && left == base) then
      .renameOnly
    else if left == base || right == base || left == right then
      .clean
    else
      .disjoint

private def lookupRenameMany (renames : List (String × String)) (s : String) : String :=
  match renames.find? (fun p => p.1 == s) with
  | some (_, dst) => dst
  | none => s

private def renamePreRefMany (renames : List (String × String)) : IxDE.PreIxon.PreRef → IxDE.PreIxon.PreRef
  | .name s => .name (lookupRenameMany renames s)
  | .hash h => .hash h

mutual
  private def renameOptExprMany (renames : List (String × String)) :
      Option IxDE.PreIxon.PreExpr → Option IxDE.PreIxon.PreExpr
    | none => none
    | some e => some (renamePreExprMany renames e)

  private def renameBinderMany (renames : List (String × String)) :
      IxDE.PreIxon.PreBinder → IxDE.PreIxon.PreBinder
    | .mk nm bi ty? => .mk nm bi (renameOptExprMany renames ty?)

  private def renameBindersMany (renames : List (String × String)) :
      List IxDE.PreIxon.PreBinder → List IxDE.PreIxon.PreBinder
    | [] => []
    | b :: rest => renameBinderMany renames b :: renameBindersMany renames rest

  private def renamePreArgsMany (renames : List (String × String)) :
      List IxDE.PreIxon.PreArg → List IxDE.PreIxon.PreArg
    | [] => []
    | .mk k e :: rest => .mk k (renamePreExprMany renames e) :: renamePreArgsMany renames rest

  private def renameFormArgMany (renames : List (String × String)) :
      IxDE.PreIxon.FormArg → IxDE.PreIxon.FormArg
    | .expr e => .expr (renamePreExprMany renames e)
    | .bind bs b => .bind (renameBindersMany renames bs) (renameFormArgMany renames b)
    | .seq xs => .seq (renameFormArgsMany renames xs)
    | .kv k v => .kv k (renameFormArgMany renames v)
    | .tag s => .tag (lookupRenameMany renames s)

  private def renameFormArgsMany (renames : List (String × String)) :
      List IxDE.PreIxon.FormArg → List IxDE.PreIxon.FormArg
    | [] => []
    | a :: rest => renameFormArgMany renames a :: renameFormArgsMany renames rest

  private def renamePreExprMany (renames : List (String × String)) :
      IxDE.PreIxon.PreExpr → IxDE.PreIxon.PreExpr
    | .var i => .var i
    | .ref r us => .ref (renamePreRefMany renames r) us
    | .sort l => .sort l
    | .lit v => .lit v
    | .hole h => .hole h
    | .app atF fn args =>
      .app atF (renamePreExprMany renames fn) (renamePreArgsMany renames args)
    | .lam bs body =>
      .lam (renameBindersMany renames bs) (renamePreExprMany renames body)
    | .pi bs ret =>
      .pi (renameBindersMany renames bs) (renamePreExprMany renames ret)
    | .letE b val body =>
      .letE (renameBinderMany renames b)
        (renamePreExprMany renames val) (renamePreExprMany renames body)
    | .ann e ty => .ann (renamePreExprMany renames e) (renamePreExprMany renames ty)
    | .proj e f => .proj (renamePreExprMany renames e) f
    | .form h args => .form (renamePreRefMany renames h) (renameFormArgsMany renames args)
end

private def renamePreCtorsMany (renames : List (String × String)) :
    List IxDE.PreIxon.PreCtor → List IxDE.PreIxon.PreCtor
  | [] => []
  | c :: rest =>
    { name := c.name
      binders := renameBindersMany renames c.binders
      retTy? := renameOptExprMany renames c.retTy? } ::
    renamePreCtorsMany renames rest

mutual
  /-- Simultaneous single-pass substitution of `renames` across a `PreDecl` (`P2-9`: eliminates
      sequential-rename capture/collision when a mutual member is already named `_mut_k`!). -/
  private def renamePreDeclMany (renames : List (String × String)) :
      IxDE.PreIxon.PreDecl → IxDE.PreIxon.PreDecl
    | .defn k nm us bs rt? bd attrs =>
      .defn k (lookupRenameMany renames nm) us (renameBindersMany renames bs)
        (renameOptExprMany renames rt?) (renamePreExprMany renames bd) attrs
    | .axio nm us bs rt attrs =>
      .axio (lookupRenameMany renames nm) us (renameBindersMany renames bs)
        (renamePreExprMany renames rt) attrs
    | .induct k nm us ps rt? cs attrs =>
      .induct k (lookupRenameMany renames nm) us (renameBindersMany renames ps)
        (renameOptExprMany renames rt?) (renamePreCtorsMany renames cs) attrs
    | .mutual ds => .mutual (renamePreDeclsMany renames ds)

  private def renamePreDeclsMany (renames : List (String × String)) :
      List IxDE.PreIxon.PreDecl → List IxDE.PreIxon.PreDecl
    | [] => []
    | d :: rest => renamePreDeclMany renames d :: renamePreDeclsMany renames rest
end

/-- Canonicalize a list of mutual declarations via SIMULTANEOUS single-pass substitution of every
    internal mutual declaration name to positional placeholders `_mut_0`, `_mut_1`, ... AND erasing
    top-level declaration names (`P1-19`, `P2-9`: capture-free even if members are named `_mut_k`!). -/
private def canonicalizeMutualDecls (ds : List IxDE.PreIxon.PreDecl) : List IxDE.PreIxon.PreDecl :=
  let indexed := ds.zipIdx
  let renames : List (String × String) := indexed.filterMap fun (d, i) =>
    let nm := IxDE.PreIxon.preDeclName d
    if nm.isEmpty then none else some (nm, s!"_mut_{i}")
  ds.map fun d =>
    match renamePreDeclMany renames d with
    | .defn k _ us bs rt bd attrs => .defn k "" us bs rt bd attrs
    | .axio _ us bs rt attrs => .axio "" us bs rt attrs
    | .induct k _ us ps rt cs attrs => .induct k "" us ps rt cs attrs
    | .mutual inner => .mutual inner

/-- Erase a `PreDecl`'s top-level symbol name (and canonicalize internal names inside `.mutual`
    blocks, `P1-19`) to compute its pure α-invariant body digest for detecting `cascadeRenameOp`
    pure renames across `IxStoreRepo` trees. -/
def bodyHashPreDecl (d : IxDE.PreIxon.PreDecl) : Address :=
  let erased : IxDE.PreIxon.PreDecl := match d with
    | .defn k _ us bs rt bd attrs => .defn k "" us bs rt bd attrs
    | .axio _ us bs rt attrs => .axio "" us bs rt attrs
    | .induct k _ us ps rt cs attrs => .induct k "" us ps rt cs attrs
    | .mutual ds => .mutual (canonicalizeMutualDecls ds)
  IxDE.PreIxon.hashPreDecl erased

/-- Project a `SemTree` into a name-erased body-hash `SemTree` using `repo.decls` when available
    (so both post-elab `IxNS` hash-preserving renames AND `PreIxon` `cascadeRenameOp` renames
    produce identical body-hash multisets!). -/
def normalizeTreeBodyHashes (repo : IxStoreRepo) (entries : List SemTreeEntry) : List SemTreeEntry :=
  entries.map fun e =>
    match e.val with
    | .resolved h =>
      match findDecl repo h with
      | some d => { e with val := .resolved (bodyHashPreDecl d) }
      | none => e
    | .conflict _ _ => e

/-- Compute a full `SemanticReviewDiff` (Case A–D) directly from three `WorkspaceRevision`s
    (`E9 0A`) stored in an `IxDE.Store.IxStoreRepo`! -/
def reviewWorkspaceRevisions (repo : IxStoreRepo)
    (baseRev leftRev rightRev : WorkspaceRevision) : Except String SemanticReviewDiff := do
  let some baseTree := findTree repo baseRev.preTreeAddr
    | throw s!"review: missing base SemTree {hex128OfAddr baseRev.preTreeAddr}"
  let some leftTree := findTree repo leftRev.preTreeAddr
    | throw s!"review: missing left SemTree {hex128OfAddr leftRev.preTreeAddr}"
  let some rightTree := findTree repo rightRev.preTreeAddr
    | throw s!"review: missing right SemTree {hex128OfAddr rightRev.preTreeAddr}"
  let mergedTree := mergeSemTrees baseTree leftTree rightTree
  let baseNorm := normalizeTreeBodyHashes repo baseTree
  let leftNorm := normalizeTreeBodyHashes repo leftTree
  let rightNorm := normalizeTreeBodyHashes repo rightTree
  let mergeClass :=
    if mergedTree.any isConflictEntry then .conflict
    else classifySemanticMerge baseNorm leftNorm rightNorm
  let leftDiff := diffSemTrees baseTree leftTree
  let rightDiff := diffSemTrees baseTree rightTree
  let renames := detectPureRenames baseNorm leftNorm ++ detectPureRenames baseNorm rightNorm
  let conflictNames := (treeConflicts mergedTree).map (·.name)
  return {
    baseRev, leftRev, rightRev, mergeClass, mergedTree,
    leftDiff, rightDiff, renames, conflictNames
  }

/-! ## 3. Deterministic Review Folding & Candidate-Only Merge Invariant (NEVER Grants Authority!) -/

structure FoldedReview where
  reviewId       : Address
  targetLane     : String
  baseRev        : GitOid
  candidateRev   : GitOid
  verdict        : ReviewVerdict
  anchoredProofs : List Address
  approvals      : List String
  records        : List ReviewRecord
  deriving BEq, Repr, Inhabited

private def reviewOrderLt (a b : Address × ReviewRecord) : Bool :=
  if a.2.lamportTs < b.2.lamportTs then true
  else if a.2.lamportTs > b.2.lamportTs then false
  else IxDE.Wiki.Wire.addrLt a.1 b.1

private def insertReviewOrdered (item : Address × ReviewRecord) :
    List (Address × ReviewRecord) → List (Address × ReviewRecord)
  | [] => [item]
  | x :: rest =>
    if item.1 == x.1 then x :: rest
    else if reviewOrderLt item x then item :: x :: rest
    else x :: insertReviewOrdered item rest

def foldReviewRecords (reviewId : Address) (recs : List (Address × ReviewRecord)) :
    Except String FoldedReview := do
  let ordered := recs.foldl (fun acc it => insertReviewOrdered it acc) []
  match ordered with
  | [] => throw s!"review {hex128OfAddr reviewId} has zero records"
  | (_, first) :: _ =>
    let mut targetLane := first.targetLane
    let mut baseRev := first.baseRev
    let mut candidateRev := first.candidateRev
    let mut verdict := first.verdict
    let mut anchoredProofs : List Address := []
    let mut approvals : List String := []
    let mut outRecs : List ReviewRecord := []
    for (_, rec_) in ordered do
      targetLane := rec_.targetLane
      baseRev := rec_.baseRev
      candidateRev := rec_.candidateRev
      verdict := rec_.verdict
      if let some p := rec_.milestoneProofAddr then
        anchoredProofs := insertUniqueSortedAddr p anchoredProofs
      if rec_.verdict == .approved then
        approvals := insertUniqueSortedStr rec_.reviewer approvals
      outRecs := outRecs ++ [rec_]
    return {
      reviewId, targetLane, baseRev, candidateRev, verdict,
      anchoredProofs, approvals, records := outRecs
    }

/-- Candidate-only merge proposal produced by a review — strictly data, NEVER authority! -/
structure MergeCandidate where
  reviewId     : Address
  targetLane   : String
  baseRev      : GitOid
  candidateRev : GitOid
  verdict      : ReviewVerdict
  approvals    : List String
  deriving BEq, Repr, Inhabited

/-- Review + authority container enforcing the IxDE 0.7 §3.1 invariant:
    merges and reviews NEVER mint, alter, or expand `AgentM.Grant` authority! -/
structure ReviewMergeState where
  authority  : Grant
  reviews    : List (Address × List (Address × ReviewRecord)) := []
  candidates : List MergeCandidate := []
  deriving BEq, Repr, Inhabited

namespace ReviewMergeState

def init (authority : Grant) : ReviewMergeState :=
  { authority, reviews := [], candidates := [] }

/-- Submit a `ReviewRecord` (`E9 1A`), verifying its PQ signature fail-closed by default
    (`requirePqSig := true`, `P1-19`), and updating `candidates` strictly as a **candidate-only**
    proposal while leaving `st.authority` 100% untouched! -/
def submitReviewDecision (st : ReviewMergeState) (reviewId : Address) (rec_ : ReviewRecord)
    (verifyPq : PqVerifier) (reviewerKeyAddr : Address)
    (requirePqSig : Bool := true) : Except String ReviewMergeState := do
  let recHash ← rec_.recordHash
  if requirePqSig || rec_.pqSignature.isSome then
    rec_.verifyPqSignature verifyPq reviewerKeyAddr
  let existing := (st.reviews.find? (fun p => p.1 == reviewId)).map Prod.snd |>.getD []
  let updatedRecs := (recHash, rec_) :: existing
  let folded ← foldReviewRecords reviewId updatedRecs
  let cand : MergeCandidate := {
    reviewId
    targetLane := folded.targetLane
    baseRev := folded.baseRev
    candidateRev := folded.candidateRev
    verdict := folded.verdict
    approvals := folded.approvals
  }
  return {
    authority := st.authority
    reviews := (reviewId, updatedRecs) :: st.reviews.filter (·.1 != reviewId)
    candidates := cand :: st.candidates.filter (·.reviewId != reviewId)
  }

/-! ## 4. Machine-Checked Soundness & Candidate-Only Authority Theorems (Standard Axioms Only) -/

/-- **Candidate-Only Merge Invariant (`review_never_grants_authority`):**
    Submitting ANY `ReviewRecord` (including `.approved` or `.merged` with valid PQ signatures)
    NEVER changes `authority` — merges & reviews strictly produce candidates and never grant
    capabilities! -/
theorem review_never_grants_authority
    {st st' : ReviewMergeState} {reviewId : Address} {rec_ : ReviewRecord}
    {verifyPq : PqVerifier} {reviewerKeyAddr : Address} {requirePqSig : Bool}
    (h : st.submitReviewDecision reviewId rec_ verifyPq reviewerKeyAddr requirePqSig = .ok st') :
    st'.authority = st.authority := by
  unfold submitReviewDecision at h
  cases hh : rec_.recordHash with
  | error e => simp [hh, bind, Except.bind] at h
  | ok recHash =>
    simp only [hh, bind, Except.bind] at h
    split at h
    · cases hv : rec_.verifyPqSignature verifyPq reviewerKeyAddr with
      | error e => simp [hv] at h
      | ok _ =>
        simp only [hv] at h
        cases hf : foldReviewRecords reviewId ((recHash, rec_) ::
            ((st.reviews.find? (fun p => p.1 == reviewId)).map Prod.snd |>.getD [])) with
        | error e => simp [hf] at h
        | ok folded =>
          simp only [hf, pure, Except.pure, Except.ok.injEq] at h
          rw [← h]
    · cases hf : foldReviewRecords reviewId ((recHash, rec_) ::
          ((st.reviews.find? (fun p => p.1 == reviewId)).map Prod.snd |>.getD [])) with
      | error e => simp [hf] at h
      | ok folded =>
        simp only [hf, pure, Except.pure, Except.ok.injEq] at h
        rw [← h]

end ReviewMergeState

/-- Exact characterization of Case D (`conflict`): `classifySemanticMerge` returns `.conflict`
    iff `IxDE.Store.mergeSemTrees` contains at least one `TreeValue.conflict` entry! -/
theorem classifySemanticMerge_conflict_iff (base left right : List SemTreeEntry) :
    classifySemanticMerge base left right = .conflict ↔
      (mergeSemTrees base left right).any isConflictEntry = true := by
  unfold classifySemanticMerge
  dsimp only
  cases hc : (mergeSemTrees base left right).any isConflictEntry with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
    by_cases h1 : (isPureRenamePair base left && (right == base || isPureRenamePair base right) ||
                   isPureRenamePair base right && left == base) = true
    · simp [h1]
    · simp only [h1]
      by_cases h2 : (left == base || right == base || left == right) = true
      · simp [h2]
      · simp [h2]

/-- Any `ReviewRecord` carrying a banned test-only `F9 11` (`legacyAkitaCat1`) PQ signature
    fails `encodeCanonical` fail-closed! -/
theorem reviewRecord_rejects_legacy_akita_sig (r : ReviewRecord) (payload : List UInt8)
    (hsig : r.pqSignature = some (ByteArray.mk ([0xF9, 0x11, 0x00, 0x06] ++ payload).toArray)) :
    (r.encodeCanonical).isOk = false := by
  unfold ReviewRecord.encodeCanonical ReviewRecord.isExactPqSignatureEnvelope
  rw [hsig]
  dsimp only
  rw [isPqSignatureHeader_rejects_legacyAkita payload]
  rfl

theorem reviewRecord_rejects_dev_version :
    (ReviewRecord.decodeCanonical (ByteArray.mk #[0xE9, 0x1A, 0xFF, 0x00, 0x00])).isOk = false := by
  decide

end IxDE.Issues.Reviews
