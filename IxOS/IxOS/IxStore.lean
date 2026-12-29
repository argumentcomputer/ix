import IxOS.IxStoreCore

/-!
# `IxOS.IxStore` — 100% Pure-Ix Typed JJ-Like Semantic VCS SIP Running Inside `ixFS`

Implements two 100% pure-Ix actors compiled via `ix` -> `ixcc --ixos` -> `ixos-compile pack`
(zero C, zero `NatLib`, zero `sorry`, zero `partial`, zero `unsafe`):

1. **`runIxStoreActor`** (`ch0 = chanRecv IxStoreReq`, `ch1 = chanSend IxStoreResp`,
   `ch2 = chanSend FsReq`, `ch3 = chanRecv FsResp`):
   - Runs as a persistent-heap typed IxOS SIP backed by an explicit attenuated `ixFS` `DirCap`
     (works identically over zero-syscall `MemFS` or host-mounted `LinuxFS --mount`!).
   - Holds live typed `PreIxon` declarations (`PreDecl`), semantic trees (`SemTree`),
     Jujutsu-style `Commit`s (with stable `changeId`s & `predecessors`), `Workspace`s,
     `Bookmark`s, and append-only `OpLog` directly in its persistent heap — **ZERO
     serialization across SIPs** (all RPCs exchange native typed Ix ADTs over Monitor
     256-bit type-checked channels `ixStoreReqHash` / `ixStoreRespHash`).
   - Serves `getDecl` / `getDeclAt` / `exportModule` zero-copy from a bounded `PF_R`
     frozen-arena cache (`FsServerStep.freezeVal`) so repeated reads across concurrent SIPs
     share the exact same immutable `PF_R` slab pointer (`ptr1 == ptr2`).
   - Persists semantic objects naturally inside `ixFS` (NO monolithic packfile!) using atomic
     CoW directory layout: `decls/<hash64>.ixp`, `commits/<cid>.ixc`, `workspaces/<ws>`,
     `bookmarks/<bm>`, and materialized compilable `views/<ws>.ixp` modules directly consumable
     by `lean-frontend-native --from-pre`.

2. **`runIxStoreDemoClientActor`** (`ch0 = fsReqCid`, `ch1 = fsRespCid`):
   9-stage live end-to-end verification client exercising dynamic `DirCap` minting +
   `spawnTyped` of `runIxStoreActor`, α-equivalence deduplication, zero-copy `PF_R` pointer
   invariance on typed `PreDecl` reads, parallel non-overlapping edits with automatic
   descendant rebasing & stable `changeId`, first-class semantic conflicts + resolution,
   reverse-dependency lookup + cascading semantic rename, JJ Operation Log `undo`, and
   `views/default.ixp` materialization inside `ixFS` with 0 slab leaks.
-/

set_option autoImplicit false

namespace IxOS.IxStore

open IxOS.PreIxon
open IxOS.Fs
open IxOS.Abi
open IxOS.FsAbi
open IxOS.FsCore
open IxOS.IxStoreCore

/-! ## 1. Bounded Zero-Copy `PF_R` Typed `PreDecl` Cache -/

def maxPfDeclCache : UInt64 := 16

structure PfDeclCacheEntry where
  declHash : Hash256
  resp     : IxStoreResp

def lookupPfDeclCache (cache : List PfDeclCacheEntry) (h : Hash256) : Option IxStoreResp :=
  match cache with
  | [] => none
  | e :: rest =>
    if Hash256.eq e.declHash h then some e.resp
    else lookupPfDeclCache rest h

def removePfDeclCache (h : Hash256) : List PfDeclCacheEntry → List PfDeclCacheEntry
  | [] => []
  | e :: rest =>
    if Hash256.eq e.declHash h then removePfDeclCache h rest
    else e :: removePfDeclCache h rest

def insertPfDeclCache (cache : List PfDeclCacheEntry) (entry : PfDeclCacheEntry) :
    List PfDeclCacheEntry :=
  takeU64 maxPfDeclCache (entry :: removePfDeclCache entry.declHash cache)

/-! ## 2. Actor 1: Pure-Ix Typed JJ-Like `IxStore` SIP (`runIxStoreActor`) -/

abbrev IxStoreEvent := FsServerEvent IxStoreReq IxStoreResp FsResp
abbrev IxStoreStep (S : Type) := FsServerStep S IxStoreResp FsReq

/-- Persistent context held natively across actor boundaries in multi-slab RAM. -/
structure IxStoreCtx where
  reqCid   : UInt64
  respCid  : UInt64
  fsReqCid : UInt64
  fsRespCid : UInt64
  repo     : IxStoreRepo
  pfCache  : List PfDeclCacheEntry

/-- State machine for `runIxStoreActor` (constructor 0 `init` is nullary so
`ctor0Word 0 = 1` matches `ixos_actor_entry`'s startup `state_word = 1ULL`). -/
inductive IxStoreState where
  | init
  | afterBootInfo
  | afterCh2      (reqCid respCid : UInt64)
  | afterCh3      (reqCid respCid fsReqCid : UInt64)
  | initFsSend    (ctx : IxStoreCtx) (pending : List FsReq)
  | initFsResp    (ctx : IxStoreCtx) (pending : List FsReq)
  | waitReq       (ctx : IxStoreCtx)
  | fsQueueSend   (ctx : IxStoreCtx) (pending : List FsReq) (reply : IxStoreResp) (quitAfter : Bool)
  | fsQueueResp   (ctx : IxStoreCtx) (pending : List FsReq) (reply : IxStoreResp) (quitAfter : Bool)
  | waitFreezeDecl (ctx : IxStoreCtx) (declHash : Hash256)
  | waitFreezeMod  (ctx : IxStoreCtx)
  | waitSendReply  (ctx : IxStoreCtx) (quitAfter : Bool) (quitCode : UInt64)

def ixStoreReply (ctx : IxStoreCtx) (resp : IxStoreResp) : IxStoreStep IxStoreState :=
  FsServerStep.sendChan ctx.respCid ixStoreRespHash resp
    (IxStoreState.waitSendReply ctx false 0)

def drainFsQueue (ctx : IxStoreCtx) (pending : List FsReq) (reply : IxStoreResp)
    (quitAfter : Bool := false) : IxStoreStep IxStoreState :=
  match pending with
  | [] =>
    FsServerStep.sendChan ctx.respCid ixStoreRespHash reply
      (IxStoreState.waitSendReply ctx quitAfter 0)
  | req :: rest =>
    FsServerStep.sendAuxChan ctx.fsReqCid fsReqHash req
      (IxStoreState.fsQueueSend ctx rest reply quitAfter)

def drainInitFs (ctx : IxStoreCtx) (pending : List FsReq) : IxStoreStep IxStoreState :=
  match pending with
  | [] =>
    FsServerStep.recvChan ctx.reqCid ixStoreReqHash 2 (IxStoreState.waitReq ctx)
  | req :: rest =>
    FsServerStep.sendAuxChan ctx.fsReqCid fsReqHash req
      (IxStoreState.initFsSend ctx rest)

/-- Build the initial natural `ixFS` directory tree (`decls`, `commits`, `bookmarks`,
`workspaces`, `views`) and persist the initial `rootCommit` + `"default"` workspace ref. -/
def initialIxFsSetup (repo : IxStoreRepo) : List FsReq :=
  let wsReqs : List FsReq :=
    match findWorkspace repo.workspaces "default" with
    | some ws => [DirCap.writeAtomicReq (ixfsWorkspacePath "default") (encodeHashRefFile ws.wcCommitId)]
    | none => []
  listApp
    [ DirCap.mkdirReq "decls"
    , DirCap.mkdirReq "commits"
    , DirCap.mkdirReq "bookmarks"
    , DirCap.mkdirReq "workspaces"
    , DirCap.mkdirReq "views"
    , DirCap.writeAtomicReq (ixfsCommitPath rootCommit.commitId) (encodeCommitRecord rootCommit) ]
    wsReqs

/-- Natural `ixFS` write for a single `PreDecl` stored at `decls/<hash64>.ixp` as a valid
canonical `.ixp` module (directly readable by `lean-frontend-native --from-pre`!). -/
def declFsWriteReq (declHash : Hash256) (decl : PreDecl) : FsReq :=
  DirCap.writeAtomicReq (ixfsDeclPath declHash) (encodePreModuleFast { imports := [], decls := [decl] })

/-- Natural `ixFS` persistence writes for workspace pointers after a repo mutation. -/
def workspaceFsWriteReqs : List Workspace → List FsReq
  | [] => []
  | w :: rest =>
    DirCap.writeAtomicReq (ixfsWorkspacePath w.name) (encodeHashRefFile w.wcCommitId) ::
    workspaceFsWriteReqs rest

def bookmarkFsWriteReqs : List Bookmark → List FsReq
  | [] => []
  | b :: rest =>
    DirCap.writeAtomicReq (ixfsBookmarkPath b.name) (encodeHashRefFile b.commitId) ::
    bookmarkFsWriteReqs rest

/-- Persist all newly rewritten resolved decls in `entries` inside `ixFS` (used by `cascadeRename`). -/
def treeDeclFsWriteReqs (repo : IxStoreRepo) : List SemTreeEntry → List FsReq
  | [] => []
  | e :: rest =>
    match e.val with
    | .resolved h =>
      match findDeclByHash repo.decls h with
      | some d => declFsWriteReq h d :: treeDeclFsWriteReqs repo rest
      | none => treeDeclFsWriteReqs repo rest
    | .conflict _ _ => treeDeclFsWriteReqs repo rest

def serveDeclFrozen (ctx : IxStoreCtx) (dh : Hash256) (decl : PreDecl) : IxStoreStep IxStoreState :=
  match lookupPfDeclCache ctx.pfCache dh with
  | some frozenResp => ixStoreReply ctx frozenResp
  | none =>
    FsServerStep.freezeVal ixStoreRespHash (IxStoreResp.okDecl dh decl)
      (IxStoreState.waitFreezeDecl ctx dh)

def handleIxStoreReq (ctx : IxStoreCtx) (req : IxStoreReq) : IxStoreStep IxStoreState :=
  match req with
  | .putDecl wsName decl =>
    match putDeclOp ctx.repo wsName decl with
    | .error e => ixStoreReply ctx (.err e)
    | .ok (repo', commit, dh, changed) =>
      let ctx' := { ctx with repo := repo' }
      let changedWord : UInt64 := if changed then 1 else 0
      let rep := IxStoreResp.okCommit commit dh changedWord
      if changed then
        let fsOps :=
          declFsWriteReq dh decl ::
          DirCap.writeAtomicReq (ixfsCommitPath commit.commitId) (encodeCommitRecord commit) ::
          listApp (workspaceFsWriteReqs repo'.workspaces) (bookmarkFsWriteReqs repo'.bookmarks)
        drainFsQueue ctx' fsOps rep
      else
        ixStoreReply ctx' rep
  | .deleteDecl wsName declName =>
    match deleteDeclOp ctx.repo wsName declName with
    | .error e => ixStoreReply ctx (.err e)
    | .ok (repo', commit) =>
      let ctx' := { ctx with repo := repo' }
      let rep := IxStoreResp.okCommit commit commit.treeHash 1
      let fsOps :=
        DirCap.writeAtomicReq (ixfsCommitPath commit.commitId) (encodeCommitRecord commit) ::
        listApp (workspaceFsWriteReqs repo'.workspaces) (bookmarkFsWriteReqs repo'.bookmarks)
      drainFsQueue ctx' fsOps rep
  | .cascadeRename wsName oldName newName =>
    match cascadeRenameOp ctx.repo wsName oldName newName with
    | .error e => ixStoreReply ctx (.err e)
    | .ok (repo', commit, cnt) =>
      let ctx' := { ctx with repo := repo' }
      let rep := IxStoreResp.okCommit commit commit.treeHash cnt
      let declOps := treeDeclFsWriteReqs repo' (treeOfCommitId repo' commit.commitId)
      let fsOps :=
        listApp declOps
          (DirCap.writeAtomicReq (ixfsCommitPath commit.commitId) (encodeCommitRecord commit) ::
            listApp (workspaceFsWriteReqs repo'.workspaces) (bookmarkFsWriteReqs repo'.bookmarks))
      drainFsQueue ctx' fsOps rep
  | .resolveConflict wsName resolvedDecl =>
    match resolveConflictOp ctx.repo wsName resolvedDecl with
    | .error e => ixStoreReply ctx (.err e)
    | .ok (repo', commit, dh) =>
      let ctx' := { ctx with repo := repo' }
      let rep := IxStoreResp.okCommit commit dh 1
      let fsOps :=
        declFsWriteReq dh resolvedDecl ::
        DirCap.writeAtomicReq (ixfsCommitPath commit.commitId) (encodeCommitRecord commit) ::
        listApp (workspaceFsWriteReqs repo'.workspaces) (bookmarkFsWriteReqs repo'.bookmarks)
      drainFsQueue ctx' fsOps rep
  | .newCommit wsName parents desc =>
    match newCommitOp ctx.repo wsName parents desc with
    | .error e => ixStoreReply ctx (.err e)
    | .ok (repo', commit) =>
      let ctx' := { ctx with repo := repo' }
      let rep := IxStoreResp.okCommit commit commit.treeHash 1
      let fsOps :=
        [ DirCap.writeAtomicReq (ixfsCommitPath commit.commitId) (encodeCommitRecord commit)
        , DirCap.writeAtomicReq (ixfsWorkspacePath wsName) (encodeHashRefFile commit.commitId) ]
      drainFsQueue ctx' fsOps rep
  | .describe wsName newDesc =>
    match describeOp ctx.repo wsName newDesc with
    | .error e => ixStoreReply ctx (.err e)
    | .ok (repo', commit) =>
      let ctx' := { ctx with repo := repo' }
      let rep := IxStoreResp.okCommit commit commit.treeHash 1
      let fsOps :=
        DirCap.writeAtomicReq (ixfsCommitPath commit.commitId) (encodeCommitRecord commit) ::
        listApp (workspaceFsWriteReqs repo'.workspaces) (bookmarkFsWriteReqs repo'.bookmarks)
      drainFsQueue ctx' fsOps rep
  | .editCommit wsName targetCid =>
    match editCommitOp ctx.repo wsName targetCid with
    | .error e => ixStoreReply ctx (.err e)
    | .ok (repo', commit) =>
      let ctx' := { ctx with repo := repo' }
      let rep := IxStoreResp.okCommit commit commit.treeHash 1
      let fsOps := [DirCap.writeAtomicReq (ixfsWorkspacePath wsName) (encodeHashRefFile commit.commitId)]
      drainFsQueue ctx' fsOps rep
  | .rebaseCommit srcCid newParentCid =>
    match rebaseCommitOp ctx.repo srcCid newParentCid with
    | .error e => ixStoreReply ctx (.err e)
    | .ok (repo', commit) =>
      let ctx' := { ctx with repo := repo' }
      let rep := IxStoreResp.okCommit commit commit.treeHash 1
      let fsOps :=
        DirCap.writeAtomicReq (ixfsCommitPath commit.commitId) (encodeCommitRecord commit) ::
        listApp (workspaceFsWriteReqs repo'.workspaces) (bookmarkFsWriteReqs repo'.bookmarks)
      drainFsQueue ctx' fsOps rep
  | .squash wsName =>
    match squashOp ctx.repo wsName with
    | .error e => ixStoreReply ctx (.err e)
    | .ok (repo', commit) =>
      let ctx' := { ctx with repo := repo' }
      let rep := IxStoreResp.okCommit commit commit.treeHash 1
      let fsOps :=
        DirCap.writeAtomicReq (ixfsCommitPath commit.commitId) (encodeCommitRecord commit) ::
        listApp (workspaceFsWriteReqs repo'.workspaces) (bookmarkFsWriteReqs repo'.bookmarks)
      drainFsQueue ctx' fsOps rep
  | .setBookmark bmName targetCid =>
    match setBookmarkOp ctx.repo bmName targetCid with
    | .error e => ixStoreReply ctx (.err e)
    | .ok repo' =>
      let ctx' := { ctx with repo := repo' }
      let fsOps := [DirCap.writeAtomicReq (ixfsBookmarkPath bmName) (encodeHashRefFile targetCid)]
      drainFsQueue ctx' fsOps (.okUnit 0)
  | .deleteBookmark bmName =>
    match deleteBookmarkOp ctx.repo bmName with
    | .error e => ixStoreReply ctx (.err e)
    | .ok repo' =>
      let ctx' := { ctx with repo := repo' }
      let fsOps := [DirCap.unlinkFileReq (ixfsBookmarkPath bmName)]
      drainFsQueue ctx' fsOps (.okUnit 0)
  | .undo _ =>
    match undoOp ctx.repo with
    | .error e => ixStoreReply ctx (.err e)
    | .ok (repo', opEntry) =>
      let ctx' := { ctx with repo := repo' }
      let fsOps := listApp (workspaceFsWriteReqs repo'.workspaces) (bookmarkFsWriteReqs repo'.bookmarks)
      drainFsQueue ctx' fsOps (.okOp opEntry)
  | .getDecl wsName declName =>
    match findWorkspace ctx.repo.workspaces wsName with
    | none => ixStoreReply ctx (.err errNoEnt)
    | some ws =>
      match getDeclAtCommit ctx.repo ws.wcCommitId declName with
      | .error e => ixStoreReply ctx (.err e)
      | .ok (dh, decl) => serveDeclFrozen ctx dh decl
  | .getDeclAt cid declName =>
    match getDeclAtCommit ctx.repo cid declName with
    | .error e => ixStoreReply ctx (.err e)
    | .ok (dh, decl) => serveDeclFrozen ctx dh decl
  | .status wsName =>
    match workspaceStatus ctx.repo wsName with
    | .error e => ixStoreReply ctx (.err e)
    | .ok st => ixStoreReply ctx (.okStatus st)
  | .listConflicts wsName =>
    match findWorkspace ctx.repo.workspaces wsName with
    | none => ixStoreReply ctx (.err errNoEnt)
    | some ws =>
      ixStoreReply ctx (.okEntries (treeConflicts (treeOfCommitId ctx.repo ws.wcCommitId)))
  | .dependents wsName declName =>
    match findWorkspace ctx.repo.workspaces wsName with
    | none => ixStoreReply ctx (.err errNoEnt)
    | some ws =>
      ixStoreReply ctx (.okNames (dependentsOf ctx.repo ws.wcCommitId declName))
  | .diffCommits fromCid toCid =>
    let diffs := diffSemTrees (treeOfCommitId ctx.repo fromCid) (treeOfCommitId ctx.repo toCid)
    ixStoreReply ctx (.okDiff diffs)
  | .getBookmark bmName =>
    match findBookmark ctx.repo.bookmarks bmName with
    | none => ixStoreReply ctx (.err errNoEnt)
    | some bm =>
      match findCommitById ctx.repo.commits bm.commitId with
      | none => ixStoreReply ctx (.err errNoEnt)
      | some c => ixStoreReply ctx (.okCommit c c.treeHash 0)
  | .exportModule wsName =>
    match findWorkspace ctx.repo.workspaces wsName with
    | none => ixStoreReply ctx (.err errNoEnt)
    | some ws =>
      match exportCommitModule ctx.repo ws.wcCommitId with
      | .error e => ixStoreReply ctx (.err e)
      | .ok preMod =>
        FsServerStep.freezeVal ixStoreRespHash (IxStoreResp.okModule ws.wcCommitId preMod)
          (IxStoreState.waitFreezeMod ctx)
  | .materializeView wsName =>
    match findWorkspace ctx.repo.workspaces wsName with
    | none => ixStoreReply ctx (.err errNoEnt)
    | some ws =>
      match exportCommitModule ctx.repo ws.wcCommitId with
      | .error e => ixStoreReply ctx (.err e)
      | .ok preMod =>
        let ixpBytes := encodePreModuleFast preMod
        let sz := byteArrayLenU64 ixpBytes
        if u64Lt maxChunkBytes sz then
          ixStoreReply ctx (.err errNoMem)
        else
          let fsOps := [DirCap.writeAtomicReq (ixfsViewPath wsName) ixpBytes]
          drainFsQueue ctx fsOps (.okUnit sz)
  | .quit code =>
    FsServerStep.sendChan ctx.respCid ixStoreRespHash (.okUnit code)
      (IxStoreState.waitSendReply ctx true code)

/-- 100% pure-Ix Typed JJ-Like `PreIxon` `IxStore` SIP running inside `ixFS` (`EntryKind.actor`).
Channels (passed via `spawnTyped`):
- `ch0`: `chanRecv IxStoreReq`
- `ch1`: `chanSend IxStoreResp`
- `ch2`: `chanSend FsReq` (backing `ixFS` `DirCap` request endpoint)
- `ch3`: `chanRecv FsResp` (backing `ixFS` `DirCap` response endpoint) -/
def runIxStoreActor (st : IxStoreState) (ev : IxStoreEvent) : IxStoreStep IxStoreState :=
  match st with
  | .init => FsServerStep.getBootInfo .afterBootInfo
  | .afterBootInfo =>
    match ev with
    | .okWord w =>
      let reqCid := (w >>> 32) &&& 0xFFFF
      let respCid := (w >>> 16) &&& 0xFFFF
      FsServerStep.getChanId 2 (.afterCh2 reqCid respCid)
    | _ => FsServerStep.exit 1
  | .afterCh2 reqCid respCid =>
    match ev with
    | .okWord fsReqCid => FsServerStep.getChanId 3 (.afterCh3 reqCid respCid fsReqCid)
    | _ => FsServerStep.exit 2
  | .afterCh3 reqCid respCid fsReqCid =>
    match ev with
    | .okWord fsRespCid =>
      let repo0 := initRepo
      let ctx : IxStoreCtx :=
        { reqCid := reqCid, respCid := respCid
          fsReqCid := fsReqCid, fsRespCid := fsRespCid
          repo := repo0, pfCache := [] }
      drainInitFs ctx (initialIxFsSetup repo0)
    | _ => FsServerStep.exit 3
  | .initFsSend ctx pending =>
    match ev with
    | .okWord _ => FsServerStep.recvChan ctx.fsRespCid fsRespHash 7 (.initFsResp ctx pending)
    | _ => FsServerStep.exit 4
  | .initFsResp ctx pending =>
    match ev with
    | .okAux _ _ => drainInitFs ctx pending
    | _ => FsServerStep.exit 5
  | .waitReq ctx =>
    match ev with
    | .okObj req _ => handleIxStoreReq ctx req
    | _ => FsServerStep.exit 0
  | .fsQueueSend ctx pending reply quitAfter =>
    match ev with
    | .okWord _ =>
      FsServerStep.recvChan ctx.fsRespCid fsRespHash 7 (.fsQueueResp ctx pending reply quitAfter)
    | _ => ixStoreReply ctx (.err errInval)
  | .fsQueueResp ctx pending reply quitAfter =>
    match ev with
    | .okAux (.err e) _ =>
      if u64Eq e errExist then drainFsQueue ctx pending reply quitAfter
      else ixStoreReply ctx (.err e)
    | .okAux _ _ => drainFsQueue ctx pending reply quitAfter
    | _ => ixStoreReply ctx (.err errInval)
  | .waitFreezeDecl ctx dh =>
    match ev with
    | .okReply frozenResp _ =>
      let entry : PfDeclCacheEntry := { declHash := dh, resp := frozenResp }
      let ctx' := { ctx with pfCache := insertPfDeclCache ctx.pfCache entry }
      ixStoreReply ctx' frozenResp
    | .err e => ixStoreReply ctx (.err e)
    | _ => ixStoreReply ctx (.err errNoMem)
  | .waitFreezeMod ctx =>
    match ev with
    | .okReply frozenMod _ => ixStoreReply ctx frozenMod
    | .err e => ixStoreReply ctx (.err e)
    | _ => ixStoreReply ctx (.err errNoMem)
  | .waitSendReply ctx quitAfter quitCode =>
    if quitAfter then FsServerStep.exit quitCode
    else
      match ev with
      | .okWord _ => FsServerStep.recvChan ctx.reqCid ixStoreReqHash 2 (.waitReq ctx)
      | _ => FsServerStep.exit 0

/-! ## 3. Actor 2: 9-Stage Live Pure-Ix E2E Verification Client (`runIxStoreDemoClientActor`) -/

abbrev IxStoreClientEvent := FsServerEvent IxStoreResp IxStoreResp FsResp
abbrev IxStoreClientStep (S : Type) := FsServerStep S IxStoreReq FsReq

-- Live `PreIxon` sample declarations (`entry` evaluates to `115` when compiled via `lean-frontend-native --from-pre`!).
private def demoExprTreeDecl : PreDecl :=
  let et := PreExpr.ref (.name "ExprTree") []
  let nat := PreExpr.ref (.name "Nat") []
  .induct .inductive "ExprTree" [] [] none
    [ { name := "lit", binders := [.mk "n" .default (some nat)], retTy? := none }
    , { name := "add", binders := [.mk "l" .default (some et), .mk "r" .default (some et)], retTy? := none }
    , { name := "mul", binders := [.mk "l" .default (some et), .mk "r" .default (some et)], retTy? := none } ]
    []

private def demoEvalTreeDecl : PreDecl :=
  let et := PreExpr.ref (.name "ExprTree") []
  let nat := PreExpr.ref (.name "Nat") []
  let callEval (v : Nat) : PreExpr :=
    .app false (.ref (.name "evalTree") []) [.mk .explicit (.var v)]
  let body :=
    .form (.name "Core.match")
      [ .seq [.expr (.var 0)]
      , .seq
          [ .kv "ctor" (.seq [.tag "ExprTree.lit", .bind [.mk "n" .default none] (.expr (.var 0))])
          , .kv "ctor" (.seq [.tag "ExprTree.add",
              .bind [.mk "l" .default none, .mk "r" .default none]
                (.expr (.app false (.ref (.name "Nat.add") [])
                  [.mk .explicit (callEval 1), .mk .explicit (callEval 0)]))])
          , .kv "ctor" (.seq [.tag "ExprTree.mul",
              .bind [.mk "l" .default none, .mk "r" .default none]
                (.expr (.app false (.ref (.name "Nat.mul") [])
                  [.mk .explicit (callEval 1), .mk .explicit (callEval 0)]))]) ] ]
  .defn .defn "evalTree" [] [.mk "t" .default (some et)] (some nat) body []

private def demoHelperADecl : PreDecl :=
  let nat := PreExpr.ref (.name "Nat") []
  .defn .defn "helperA" [] [.mk "x" .default (some nat)] (some nat)
    (.app false (.ref (.name "Nat.add") []) [.mk .explicit (.var 0), .mk .explicit (.lit (.nat 10))]) []

private def demoHelperAAlphaDecl : PreDecl :=
  let nat := PreExpr.ref (.name "Nat") []
  .defn .defn "helperA" [] [.mk "renamedArg" .default (some nat)] (some nat)
    (.app false (.ref (.name "Nat.add") []) [.mk .explicit (.var 0), .mk .explicit (.lit (.nat 10))]) []

private def demoHelperBDecl : PreDecl :=
  let nat := PreExpr.ref (.name "Nat") []
  .defn .defn "helperB" [] [.mk "y" .default (some nat)] (some nat)
    (.app false (.ref (.name "Nat.mul") []) [.mk .explicit (.var 0), .mk .explicit (.lit (.nat 2))]) []

private def mkLitE (n : Nat) : PreExpr :=
  .app false (.ref (.name "ExprTree.lit") []) [.mk .explicit (.lit (.nat n))]

private def mkAddE (a b : PreExpr) : PreExpr :=
  .app false (.ref (.name "ExprTree.add") []) [.mk .explicit a, .mk .explicit b]

private def mkMulE (a b : PreExpr) : PreExpr :=
  .app false (.ref (.name "ExprTree.mul") []) [.mk .explicit a, .mk .explicit b]

private def demoEntryV1Decl : PreDecl :=
  let nat := PreExpr.ref (.name "Nat") []
  .defn .defn "entry" [] [] (some nat)
    (.app false (.ref (.name "helperA") []) [.mk .explicit (.lit (.nat 32))]) []

/-- Evaluates to `((3+4)*(5+3) + 4) + helperA(45) = 60 + 55 = 115`! -/
private def demoEntryV2Decl : PreDecl :=
  let nat := PreExpr.ref (.name "Nat") []
  let treeExpr := mkAddE (mkMulE (mkAddE (mkLitE 3) (mkLitE 4)) (mkAddE (mkLitE 5) (mkLitE 3))) (mkLitE 4)
  .defn .defn "entry" [] [] (some nat)
    (.app false (.ref (.name "Nat.add") [])
      [ .mk .explicit (.app false (.ref (.name "evalTree") []) [.mk .explicit treeExpr])
      , .mk .explicit (.app false (.ref (.name "helperA") []) [.mk .explicit (.lit (.nat 45))]) ]) []

private def demoEntryAltDecl : PreDecl :=
  let nat := PreExpr.ref (.name "Nat") []
  .defn .defn "entry" [] [] (some nat)
    (.app false (.ref (.name "helperA") []) [.mk .explicit (.lit (.nat 99))]) []

structure IxStoreCliCtx where
  fsReqCid    : UInt64
  fsRespCid   : UInt64
  storeReqCid : UInt64
  storeRespCid : UInt64
  baseChangeId : Hash256
  helperAHash  : Hash256
  commitAfterA : Hash256
  mainCid      : Hash256
  featBChId    : Hash256
  featBOldCid  : Hash256
  featCCid     : Hash256
  pfPtr1       : UInt64

inductive CliRpcPhase where
  | s1PutExprTree
  | s1PutEvalTree
  | s1PutHelperA
  | s1PutEntryV1
  | s2PutHelperAAlpha
  | s3GetDeclWarm1
  | s3GetDeclWarm2
  | s4SetMainBm
  | s4NewFeatB
  | s4PutHelperB
  | s4SetFeatBBm
  | s4EditMain
  | s4PutEntryV2OnMain
  | s4CheckFeatBRebased
  | s5NewFeatC
  | s5PutEntryAlt
  | s5MergeMainAndC
  | s5ListConflicts
  | s5ResolveEntry
  | s5VerifyResolved
  | s6Dependents
  | s6CascadeRename
  | s7Undo
  | s7VerifyUndo
  | s8Materialize
  | s8ExportMod
  | s9StoreQuit

inductive CliLogNext where
  | after901 | after902 | after903 | after904 | after905
  | after906 | after907 | after908 | after900

inductive IxStoreClientState where
  | init
  | s0BootInfo
  | s0MkdirSend   (fsReqCid fsRespCid : UInt64)
  | s0MkdirResp   (fsReqCid fsRespCid : UInt64)
  | s0MintSend    (fsReqCid fsRespCid : UInt64)
  | s0MintResp    (fsReqCid fsRespCid : UInt64)
  | s0OpenReq     (fsReqCid fsRespCid subFsReq subFsResp : UInt64)
  | s0OpenResp    (fsReqCid fsRespCid subFsReq subFsResp storeReqCid : UInt64)
  | s0WaitSpawn   (ctx : IxStoreCliCtx)
  | waitSend      (ctx : IxStoreCliCtx) (phase : CliRpcPhase)
  | waitResp      (ctx : IxStoreCliCtx) (phase : CliRpcPhase)
  | waitFsQuitSend (ctx : IxStoreCliCtx)
  | waitFsQuitResp (ctx : IxStoreCliCtx)
  | afterLog      (ctx : IxStoreCliCtx) (next : CliLogNext)
  | fail          (code : UInt64)

private def cliFail (step detail : UInt64) : IxStoreClientStep IxStoreClientState :=
  FsServerStep.log 999 step detail (.fail step)

private def sendStoreRpc (ctx : IxStoreCliCtx) (phase : CliRpcPhase) (req : IxStoreReq) :
    IxStoreClientStep IxStoreClientState :=
  FsServerStep.sendChan ctx.storeReqCid ixStoreReqHash req (.waitSend ctx phase)

private def zeroHash : Hash256 := Hash256.mk8 0 0 0 0 0 0 0 0

private def advanceAfterLog (ctx : IxStoreCliCtx) (next : CliLogNext) :
    IxStoreClientStep IxStoreClientState :=
  match next with
  | .after901 =>
    sendStoreRpc ctx .s2PutHelperAAlpha (.putDecl "default" demoHelperAAlphaDecl)
  | .after902 =>
    sendStoreRpc ctx .s3GetDeclWarm1 (.getDecl "default" "helperA")
  | .after903 =>
    sendStoreRpc ctx .s4SetMainBm (.setBookmark "main" ctx.mainCid)
  | .after904 =>
    sendStoreRpc ctx .s5NewFeatC (.newCommit "default" [ctx.featBOldCid] "feat-c")
  | .after905 =>
    sendStoreRpc ctx .s6Dependents (.dependents "default" "helperA")
  | .after906 =>
    sendStoreRpc ctx .s7Undo (.undo 0)
  | .after907 =>
    sendStoreRpc ctx .s8Materialize (.materializeView "default")
  | .after908 =>
    sendStoreRpc ctx .s9StoreQuit (.quit 0)
  | .after900 =>
    FsServerStep.sendAuxChan ctx.fsReqCid fsReqHash DirCap.quitReq (.waitFsQuitSend ctx)

private def handleCliResp (ctx : IxStoreCliCtx) (phase : CliRpcPhase)
    (resp : IxStoreResp) (infoPtr : UInt64) : IxStoreClientStep IxStoreClientState :=
  match phase with
  | .s1PutExprTree =>
    match resp with
    | .okCommit c _ ch =>
      if !u64Eq ch 1 then cliFail 101 ch
      else sendStoreRpc { ctx with baseChangeId := c.changeId } .s1PutEvalTree (.putDecl "default" demoEvalTreeDecl)
    | _ => cliFail 102 0
  | .s1PutEvalTree =>
    match resp with
    | .okCommit c _ ch =>
      if !u64Eq ch 1 || !Hash256.eq c.changeId ctx.baseChangeId then cliFail 103 ch
      else sendStoreRpc ctx .s1PutHelperA (.putDecl "default" demoHelperADecl)
    | _ => cliFail 104 0
  | .s1PutHelperA =>
    match resp with
    | .okCommit c dh ch =>
      if !u64Eq ch 1 || !Hash256.eq c.changeId ctx.baseChangeId then cliFail 105 ch
      else
        let ctx' := { ctx with helperAHash := dh }
        sendStoreRpc ctx' .s1PutEntryV1 (.putDecl "default" demoEntryV1Decl)
    | _ => cliFail 106 0
  | .s1PutEntryV1 =>
    match resp with
    | .okCommit c _ ch =>
      if !u64Eq ch 1 || !Hash256.eq c.changeId ctx.baseChangeId then cliFail 107 ch
      else
        let ctx' := { ctx with commitAfterA := c.commitId, mainCid := c.commitId }
        FsServerStep.log 901 4 1 (.afterLog ctx' .after901)
    | _ => cliFail 108 0
  | .s2PutHelperAAlpha =>
    match resp with
    | .okCommit c dh ch =>
      -- α-equivalent edit MUST be deduplicated (`ch == 0`, identical `declHash` & `commitId`)!
      if !u64Eq ch 0 || !Hash256.eq dh ctx.helperAHash || !Hash256.eq c.commitId ctx.commitAfterA then
        cliFail 201 ch
      else
        FsServerStep.log 902 1 0 (.afterLog ctx .after902)
    | _ => cliFail 202 0
  | .s3GetDeclWarm1 =>
    match resp with
    | .okDecl dh d =>
      if !Hash256.eq dh ctx.helperAHash || !strEq (preDeclName d) "helperA" || u64Eq infoPtr 0 then
        cliFail 301 infoPtr
      else
        sendStoreRpc { ctx with pfPtr1 := infoPtr } .s3GetDeclWarm2 (.getDecl "default" "helperA")
    | _ => cliFail 302 0
  | .s3GetDeclWarm2 =>
    match resp with
    | .okDecl dh d =>
      -- Second read MUST hit the exact same `PF_R` frozen slab pointer (`infoPtr == pfPtr1`)!
      if !Hash256.eq dh ctx.helperAHash || !strEq (preDeclName d) "helperA" || !u64Eq infoPtr ctx.pfPtr1 then
        cliFail 303 infoPtr
      else
        FsServerStep.log 903 1 1 (.afterLog ctx .after903)
    | _ => cliFail 304 0
  | .s4SetMainBm =>
    match resp with
    | .okUnit _ =>
      sendStoreRpc ctx .s4NewFeatB (.newCommit "default" [ctx.mainCid] "feat-b")
    | _ => cliFail 401 0
  | .s4NewFeatB =>
    match resp with
    | .okCommit c _ _ =>
      sendStoreRpc { ctx with featBChId := c.changeId } .s4PutHelperB (.putDecl "default" demoHelperBDecl)
    | _ => cliFail 402 0
  | .s4PutHelperB =>
    match resp with
    | .okCommit c _ _ =>
      let ctx' := { ctx with featBOldCid := c.commitId }
      sendStoreRpc ctx' .s4SetFeatBBm (.setBookmark "feat-b" c.commitId)
    | _ => cliFail 403 0
  | .s4SetFeatBBm =>
    match resp with
    | .okUnit _ =>
      sendStoreRpc ctx .s4EditMain (.editCommit "default" ctx.mainCid)
    | _ => cliFail 404 0
  | .s4EditMain =>
    match resp with
    | .okCommit _ _ _ =>
      sendStoreRpc ctx .s4PutEntryV2OnMain (.putDecl "default" demoEntryV2Decl)
    | _ => cliFail 405 0
  | .s4PutEntryV2OnMain =>
    match resp with
    | .okCommit c _ ch =>
      if !u64Eq ch 1 then cliFail 406 ch
      else
        let ctx' := { ctx with mainCid := c.commitId }
        sendStoreRpc ctx' .s4CheckFeatBRebased (.getBookmark "feat-b")
    | _ => cliFail 407 0
  | .s4CheckFeatBRebased =>
    match resp with
    | .okCommit rebasedB _ _ =>
      -- `feat-b` MUST have been auto-rebased onto updated `main`: same `changeId`, new `commitId`!
      if !Hash256.eq rebasedB.changeId ctx.featBChId || Hash256.eq rebasedB.commitId ctx.featBOldCid then
        cliFail 408 0
      else
        FsServerStep.log 904 1 0 (.afterLog ctx .after904)
    | _ => cliFail 409 0
  | .s5NewFeatC =>
    match resp with
    | .okCommit _ _ _ =>
      -- `feat-c` branches from `featBOldCid` (which holds `entry V1`, sharing `commitAfterA`
      -- history before `main` moved `entry` to `V2`), so updating `entry` to `Alt` diverges
      -- cleanly from `mainCid` and produces a genuine 3-way semantic conflict on merge.
      sendStoreRpc ctx .s5PutEntryAlt (.putDecl "default" demoEntryAltDecl)
    | _ => cliFail 501 0
  | .s5PutEntryAlt =>
    match resp with
    | .okCommit c _ _ =>
      let ctx' := { ctx with featCCid := c.commitId }
      sendStoreRpc ctx' .s5MergeMainAndC (.newCommit "default" [ctx.mainCid, c.commitId] "merge-main-c")
    | _ => cliFail 502 0
  | .s5MergeMainAndC =>
    match resp with
    | .okCommit _ _ _ =>
      sendStoreRpc ctx .s5ListConflicts (.listConflicts "default")
    | _ => cliFail 503 0
  | .s5ListConflicts =>
    match resp with
    | .okEntries confs =>
      if !u64Eq (listLenU64 confs) 1 then cliFail 504 (listLenU64 confs)
      else sendStoreRpc ctx .s5ResolveEntry (.resolveConflict "default" demoEntryV2Decl)
    | _ => cliFail 505 0
  | .s5ResolveEntry =>
    match resp with
    | .okCommit _ _ _ =>
      sendStoreRpc ctx .s5VerifyResolved (.listConflicts "default")
    | _ => cliFail 506 0
  | .s5VerifyResolved =>
    match resp with
    | .okEntries confs =>
      if !u64Eq (listLenU64 confs) 0 then cliFail 507 (listLenU64 confs)
      else FsServerStep.log 905 1 0 (.afterLog ctx .after905)
    | _ => cliFail 508 0
  | .s6Dependents =>
    match resp with
    | .okNames deps =>
      if !strInList "entry" deps then cliFail 601 (listLenU64 deps)
      else sendStoreRpc ctx .s6CascadeRename (.cascadeRename "default" "helperA" "computeA")
    | _ => cliFail 602 0
  | .s6CascadeRename =>
    match resp with
    | .okCommit _ _ affected =>
      if !u64Eq affected 2 then cliFail 603 affected
      else FsServerStep.log 906 affected 1 (.afterLog ctx .after906)
    | _ => cliFail 604 0
  | .s7Undo =>
    match resp with
    | .okOp _ =>
      sendStoreRpc ctx .s7VerifyUndo (.getDecl "default" "helperA")
    | _ => cliFail 701 0
  | .s7VerifyUndo =>
    match resp with
    | .okDecl dh _ =>
      if !Hash256.eq dh ctx.helperAHash then cliFail 702 0
      else FsServerStep.log 907 1 1 (.afterLog ctx .after907)
    | _ => cliFail 703 0
  | .s8Materialize =>
    match resp with
    | .okUnit sz =>
      if u64Eq sz 0 then cliFail 801 0
      else sendStoreRpc ctx .s8ExportMod (.exportModule "default")
    | _ => cliFail 802 0
  | .s8ExportMod =>
    match resp with
    | .okModule _ preMod =>
      let nDecls := listLenU64 preMod.decls
      if !u64Eq nDecls 5 then cliFail 803 nDecls
      else FsServerStep.log 908 nDecls 1 (.afterLog ctx .after908)
    | _ => cliFail 804 0
  | .s9StoreQuit =>
    match resp with
    | .okUnit _ =>
      FsServerStep.log 900 1 9 (.afterLog ctx .after900)
    | _ => cliFail 901 0

def runIxStoreDemoClientActor (st : IxStoreClientState) (ev : IxStoreClientEvent) :
    IxStoreClientStep IxStoreClientState :=
  match st with
  | .init => FsServerStep.getBootInfo .s0BootInfo
  | .s0BootInfo =>
    match ev with
    | .okWord w =>
      let fsReqCid := (w >>> 32) &&& 0xFFFF
      let fsRespCid := (w >>> 16) &&& 0xFFFF
      FsServerStep.sendAuxChan fsReqCid fsReqHash (DirCap.mkdirReq "ixstore")
        (.s0MkdirSend fsReqCid fsRespCid)
    | _ => cliFail 1 0
  | .s0MkdirSend fsReqCid fsRespCid =>
    match ev with
    | .okWord _ => FsServerStep.recvChan fsRespCid fsRespHash 7 (.s0MkdirResp fsReqCid fsRespCid)
    | _ => cliFail 2 0
  | .s0MkdirResp fsReqCid fsRespCid =>
    match ev with
    | .okAux _ _ =>
      FsServerStep.sendAuxChan fsReqCid fsReqHash (DirCap.mintSubdirReq "ixstore" true)
        (.s0MintSend fsReqCid fsRespCid)
    | _ => cliFail 3 0
  | .s0MintSend fsReqCid fsRespCid =>
    match ev with
    | .okWord _ => FsServerStep.recvChan fsRespCid fsRespHash 7 (.s0MintResp fsReqCid fsRespCid)
    | _ => cliFail 4 0
  | .s0MintResp fsReqCid fsRespCid =>
    match ev with
    | .okAux (.okSubdir subReq subResp) _ =>
      FsServerStep.openChan ixStoreReqHash 4 (.s0OpenReq fsReqCid fsRespCid subReq subResp)
    | _ => cliFail 5 0
  | .s0OpenReq fsReqCid fsRespCid subReq subResp =>
    match ev with
    | .okWord storeReqCid =>
      FsServerStep.openChan ixStoreRespHash 4
        (.s0OpenResp fsReqCid fsRespCid subReq subResp storeReqCid)
    | _ => cliFail 6 0
  | .s0OpenResp fsReqCid fsRespCid subReq subResp storeReqCid =>
    match ev with
    | .okWord storeRespCid =>
      let ctx : IxStoreCliCtx :=
        { fsReqCid := fsReqCid, fsRespCid := fsRespCid
          storeReqCid := storeReqCid, storeRespCid := storeRespCid
          baseChangeId := zeroHash, helperAHash := zeroHash
          commitAfterA := zeroHash, mainCid := zeroHash
          featBChId := zeroHash, featBOldCid := zeroHash
          featCCid := zeroHash, pfPtr1 := 0 }
      let args : List DynSpawnArg :=
        [ DynSpawnArg.chanRecv storeReqCid ixStoreReqHash
        , DynSpawnArg.chanSend storeRespCid ixStoreRespHash
        , DynSpawnArg.chanSend subReq fsReqHash
        , DynSpawnArg.chanRecv subResp fsRespHash ]
      FsServerStep.spawnTyped ixStoreAddr args (.s0WaitSpawn ctx)
    | _ => cliFail 7 0
  | .s0WaitSpawn ctx =>
    match ev with
    | .okWord _ =>
      sendStoreRpc ctx .s1PutExprTree (.putDecl "default" demoExprTreeDecl)
    | _ => cliFail 8 0
  | .waitSend ctx phase =>
    match ev with
    | .okWord _ =>
      FsServerStep.recvChan ctx.storeRespCid ixStoreRespHash 2 (.waitResp ctx phase)
    | _ => cliFail 9 0
  | .waitResp ctx phase =>
    match ev with
    | .okObj resp infoPtr => handleCliResp ctx phase resp infoPtr
    | _ => cliFail 10 0
  | .afterLog ctx next =>
    advanceAfterLog ctx next
  | .waitFsQuitSend ctx =>
    match ev with
    | .okWord _ => FsServerStep.recvChan ctx.fsRespCid fsRespHash 7 (.waitFsQuitResp ctx)
    | _ => FsServerStep.exit 0
  | .waitFsQuitResp _ => FsServerStep.exit 0
  | .fail code => FsServerStep.exit code

end IxOS.IxStore
