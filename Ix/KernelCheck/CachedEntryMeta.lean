module

public import IxCK.Kernel.Cached.Installed
public import IxCK.Kernel.Cached.Policy

@[expose] public section

/-! # Monomorphic `@[noinline]` `IxCK` entry points for `.meta` mode

Centralizes `@[specialize mode md]` codegen for `Ix.Kernel.Cached` in `.meta`
mode into a single leaf module so callers across `Ix/` call compiled symbols
instead of re-specializing `CoreC`/`Installed` in every importing module.
Every wrapper is definitionally (`rfl`) equal to its `Ix.Kernel.Cached` target. -/

namespace Ix.KernelCheck.CachedEntryMeta

open Ix.Kernel Ix.Kernel.Cached

@[noinline] def checkDeclsVerifiedMeta (ev : Evidences .meta)
    (ds : Array (Declaration .meta)) (cfg : FoldConfig := {}) :
    Except (CheckError .meta × Nat) (Env .meta) :=
  checkDecls .verified ev ds cfg

@[noinline] def annotDeclStepVerifiedMeta (ev : Evidences .meta)
    (p : Nat × FEnv .meta × Array (PendingCheck .meta))
    (pd : Declaration .meta) (s : CState .meta) :
    Except (CheckError .meta × Nat)
      ((Nat × FEnv .meta × Array (PendingCheck .meta)) × CState .meta) :=
  annotDeclStep .verified ev p pd s

@[noinline] def annotDeclStepWithUserAxiomsVerifiedMeta (ev : Evidences .meta)
    (p : Nat × FEnv .meta × Array (PendingCheck .meta))
    (pd : Declaration .meta) (s : CState .meta) :
    Except (CheckError .meta × Nat)
      ((Nat × FEnv .meta × Array (PendingCheck .meta)) × CState .meta) :=
  annotDeclStepWithUserAxioms .verified ev p pd s

@[noinline] def checkPendingVerifiedMeta (fe : FEnv .meta)
    (pc : PendingCheck .meta) (s : CState .meta) :
    Except (CheckError .meta) (Unit × CState .meta) :=
  checkPending .verified fe pc s

@[noinline] def checkPendingListVerifiedMeta (fe : FEnv .meta)
    (pcs : List (PendingCheck .meta)) (core : CoreConfig := {}) :
    Except (CheckError .meta × Nat) Unit :=
  checkPendingList .verified fe pcs core

end Ix.KernelCheck.CachedEntryMeta

end
