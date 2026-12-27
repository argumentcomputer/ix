/-!
# 100% Pure-Lean Typed Object & Actor Orchestrator SIP (`TypedOrchestrator.lean`)

Compiled **100% from Lean to native x86-64 `.ixsip`** via `ix` -> replay-verified `ixcc`
-> `ixos-compile pack --entry ...:actor` (ZERO C compiler anywhere in the demo!).

Orchestrates four independently compiled pure-Lean SIPs across 4 CPU cores with zero
serialization and zero byte streams:
  - Capability slots (explicitly bound at spawn):
      slot 0: `ProdMod.buildExpr`      (`Nat -> Expr`)
      slot 1: `ConsMod.evalArith`      (`FROZEN Expr -> Nat`)
      slot 2: `ConsMod.doubleArith`    (`FROZEN Expr -> Expr`)
      slot 3: `ConsMod.doubleArith`    (`OWNED Expr -> OWNED Expr`, Perceus FBIP!)
      slot 4: `BadMod.evalBad`         (`FROZEN BadExpr -> Nat`, adversarial mismatch!)
  - Bidirectional zero-copy typed IPC channels (`chan0` = `Expr`, `chan1` = `CacheReply`)
    connected to stateful persistent-heap `AstCacheService.lean` (`CacheMod.cacheStep`),
    whose `CacheMod.CacheReply` is α-equivalent to `OrchMod.OrchReply`!
-/

namespace OrchMod

inductive OrchExpr where
  | lit (n : UInt64)
  | add (a b : OrchExpr)
  | mul (a b : OrchExpr)

inductive OrchReply where
  | reply (cnt val sum : UInt64)

inductive ActorEvent (A B : Type) where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : A) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : B) (info : UInt64)

inductive ActorStep (S Out : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : Out) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : Out) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : Out) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : Out) (retOwned : UInt64) (next : S)

inductive OrchState where
  | init
  | afterBuildFrozen
  | afterBadCheck    (e0 : OrchExpr)
  | doEvalFrozen     (e0 : OrchExpr)
  | afterEvalFrozen  (e0 : OrchExpr)
  | doSendFrozen     (e0 : OrchExpr)
  | afterSendFrozen  (e0 : OrchExpr)
  | afterRecvReply1  (e0 : OrchExpr)
  | doBuildOwned
  | afterBuildOwned
  | afterFbipDouble
  | doSendOwned      (fbipE : OrchExpr)
  | afterSendOwned
  | afterRecvReply2
  | done

private def isZero64 (x : UInt64) : Bool :=
  match x.toNat with
  | 0 => true
  | _ + 1 => false

private def eq64 (a b : UInt64) : Bool :=
  isZero64 (a ^^^ b)

/-- 100% pure-Lean persistent-heap orchestrator driving `.pure` & `.actor` Lean SIPs. -/
def orchStep (st : OrchState) (ev : ActorEvent OrchExpr OrchReply) :
    ActorStep OrchState OrchExpr :=
  match st with
  | OrchState.init =>
    -- 1. Direct isolated `.pure` call: `ProdMod.buildExpr(5)` -> FROZEN (`PF_R`) `OrchExpr`!
    ActorStep.callWord 0 5 0 OrchState.afterBuildFrozen

  | OrchState.afterBuildFrozen =>
    match ev with
    | ActorEvent.okObj e0 _ =>
      -- 2. Adversarial: try passing `ProdMod.Expr` to `BadMod.evalBad` (slot 4) -> MUST fail closed!
      ActorStep.callFrozen 4 e0 0 (OrchState.afterBadCheck e0)
    | _ => ActorStep.exit 10

  | OrchState.afterBadCheck e0 =>
    match ev with
    | ActorEvent.err _ =>
      ActorStep.log 101 1 0 (OrchState.doEvalFrozen e0)
    | _ => ActorStep.exit 11

  | OrchState.doEvalFrozen e0 =>
    -- 3. Direct zero-copy `PF_R` call: `ConsMod.evalArith(e0)` (slot 1) -> expect 89!
    ActorStep.callFrozen 1 e0 0 (OrchState.afterEvalFrozen e0)

  | OrchState.afterEvalFrozen e0 =>
    match ev with
    | ActorEvent.okWord v =>
      bif eq64 v 89 then
        ActorStep.log 102 v 0 (OrchState.doSendFrozen e0)
      else ActorStep.exit 12
    | _ => ActorStep.exit 13

  | OrchState.doSendFrozen e0 =>
    -- 4. Forward exact `PF_R` frozen pointer `e0` ZERO-COPY to stateful `AstCacheService` on `chan0`!
    ActorStep.sendFrozen 0 e0 (OrchState.afterSendFrozen e0)

  | OrchState.afterSendFrozen e0 =>
    match ev with
    | ActorEvent.okWord _ =>
      ActorStep.recv 1 (OrchState.afterRecvReply1 e0)
    | _ => ActorStep.exit 14

  | OrchState.afterRecvReply1 _e0 =>
    match ev with
    | ActorEvent.okReply (OrchReply.reply cnt val sum) _ =>
      bif eq64 cnt 1 && eq64 val 89 && eq64 sum 89 then
        ActorStep.log 103 cnt val OrchState.doBuildOwned
      else ActorStep.exit 15
    | _ => ActorStep.exit 16

  | OrchState.doBuildOwned =>
    -- 5. Direct `.pure` call: `ProdMod.buildExpr(5)` -> UNIQUE (`!`) `OWNED` slab (`retOwned = 1`)!
    ActorStep.callWord 0 5 1 OrchState.afterBuildOwned

  | OrchState.afterBuildOwned =>
    match ev with
    | ActorEvent.okObj ownE _ =>
      -- 6. Unique (`!`) `OWNED` call: `ConsMod.doubleArith(ownE)` (slot 3, `retOwned = 1`) -> FBIP IN-PLACE!
      ActorStep.callOwned 3 ownE 1 OrchState.afterFbipDouble
    | _ => ActorStep.exit 17

  | OrchState.afterFbipDouble =>
    match ev with
    | ActorEvent.okObj fbipE fbipOk =>
      -- Verify in pure Lean that `out_ptr == in_ptr` AND `bump_delta == 0B` (100% Perceus FBIP)!
      bif eq64 fbipOk 1 then
        ActorStep.log 104 fbipOk 0 (OrchState.doSendOwned fbipE)
      else ActorStep.exit 18
    | _ => ActorStep.exit 19

  | OrchState.doSendOwned fbipE =>
    -- 7. Transfer the exact FBIP-mutated `OWNED` AST zero-copy to `AstCacheService` on `chan0`!
    ActorStep.sendOwned 0 fbipE OrchState.afterSendOwned

  | OrchState.afterSendOwned =>
    match ev with
    | ActorEvent.okWord _ =>
      ActorStep.recv 1 OrchState.afterRecvReply2
    | _ => ActorStep.exit 20

  | OrchState.afterRecvReply2 =>
    match ev with
    | ActorEvent.okReply (OrchReply.reply cnt val sum) _ =>
      -- Expect count=2, val=2954, and sum=89+2954=3043 (re-evaluating cached PF_R AST from request 1!)
      bif eq64 cnt 2 && eq64 val 2954 && eq64 sum 3043 then
        ActorStep.log 105 val sum OrchState.done
      else ActorStep.exit 21
    | _ => ActorStep.exit 22

  | OrchState.done =>
    ActorStep.exit 0

end OrchMod
