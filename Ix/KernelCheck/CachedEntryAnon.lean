module

public import IxCK.Kernel.Cached.Installed
public import IxCK.Kernel.Cached.Policy

@[expose] public section

/-! # Monomorphic `@[noinline]` `IxCK` entry points for `.anon` mode

Centralizes `@[specialize mode md]` codegen for `Ix.Kernel.Cached` in `.anon`
mode into a single leaf module so callers across `Ix/` call compiled symbols
instead of re-specializing `CoreC`/`Installed` in every importing module.
Every wrapper is definitionally (`rfl`) equal to its `Ix.Kernel.Cached` target. -/

namespace Ix.KernelCheck.CachedEntryAnon

open Ix.Kernel Ix.Kernel.Cached

@[noinline] def checkDeclsVerifiedAnon (ev : Evidences .anon)
    (ds : Array (Declaration .anon)) (cfg : FoldConfig := {}) :
    Except (CheckError .anon × Nat) (Env .anon) :=
  checkDecls .verified ev ds cfg

@[noinline] def annotDeclStepVerifiedAnon (ev : Evidences .anon)
    (p : Nat × FEnv .anon × Array (PendingCheck .anon))
    (pd : Declaration .anon) (s : CState .anon) :
    Except (CheckError .anon × Nat)
      ((Nat × FEnv .anon × Array (PendingCheck .anon)) × CState .anon) :=
  annotDeclStep .verified ev p pd s

@[noinline] def annotDeclStepWithUserAxiomsVerifiedAnon (ev : Evidences .anon)
    (p : Nat × FEnv .anon × Array (PendingCheck .anon))
    (pd : Declaration .anon) (s : CState .anon) :
    Except (CheckError .anon × Nat)
      ((Nat × FEnv .anon × Array (PendingCheck .anon)) × CState .anon) :=
  annotDeclStepWithUserAxioms .verified ev p pd s

@[noinline] def checkPendingVerifiedAnon (fe : FEnv .anon)
    (pc : PendingCheck .anon) (s : CState .anon) :
    Except (CheckError .anon) (Unit × CState .anon) :=
  checkPending .verified fe pc s

@[noinline] def checkPendingListVerifiedAnon (fe : FEnv .anon)
    (pcs : List (PendingCheck .anon)) (core : CoreConfig := {}) :
    Except (CheckError .anon × Nat) Unit :=
  checkPendingList .verified fe pcs core

set_option warn.classDefReducibility false in
@[noinline] def coreKnotIVerifiedAnon (fe : FEnv .anon) (fuel : Nat) :
    CoreFnsI .anon :=
  coreKnotI .verified fe fuel

@[noinline] def annotConstantValCVerifiedAnon (fe : FEnv .anon)
    (cv : ConstantVal .anon) (s : CState .anon) :
    Except (CheckError .anon) ((ConstantVal .anon × Expr .anon) × CState .anon) :=
  annotConstantValC .verified fe cv s

@[noinline] def annotPwPiIAnon (r : CoreFnsI .anon) (fe : FEnv .anon)
    (depth : Nat) (body' : Expr .anon) : CheckCM .anon PropWhen :=
  annotPwPiI r fe depth body'

@[noinline] def annotPwLamIAnon (r : CoreFnsI .anon) (fe : FEnv .anon)
    (depth : Nat) (body' : Expr .anon) : CheckCM .anon PropWhen :=
  annotPwLamI r fe depth body'

end Ix.KernelCheck.CachedEntryAnon

end
