module

public import IxCK.Kernel.Cached.Installed
public import IxCK.Kernel.Cached.Policy

@[expose] public section

/-! # Monomorphic `@[noinline]` `IxCK` entry points for `.source` mode

Centralizes `@[specialize mode md]` codegen for `Ix.Kernel.Cached` in `.source`
mode into a single leaf module so callers across `Ix/` call compiled symbols
instead of re-specializing `CoreC`/`Installed` in every importing module.
Every wrapper is definitionally (`rfl`) equal to its `Ix.Kernel.Cached` target. -/

namespace Ix.KernelCheck.CachedEntrySource

open Ix.Kernel Ix.Kernel.Cached

@[noinline] def checkDeclsVerifiedSource (ev : Evidences .source)
    (ds : Array (Declaration .source)) (cfg : FoldConfig := {}) :
    Except (CheckError .source × Nat) (Env .source) :=
  checkDecls .verified ev ds cfg

@[noinline] def annotDeclStepVerifiedSource (ev : Evidences .source)
    (p : Nat × FEnv .source × Array (PendingCheck .source))
    (pd : Declaration .source) (s : CState .source) :
    Except (CheckError .source × Nat)
      ((Nat × FEnv .source × Array (PendingCheck .source)) × CState .source) :=
  annotDeclStep .verified ev p pd s

@[noinline] def annotDeclStepWithUserAxiomsVerifiedSource (ev : Evidences .source)
    (p : Nat × FEnv .source × Array (PendingCheck .source))
    (pd : Declaration .source) (s : CState .source) :
    Except (CheckError .source × Nat)
      ((Nat × FEnv .source × Array (PendingCheck .source)) × CState .source) :=
  annotDeclStepWithUserAxioms .verified ev p pd s

@[noinline] def annotDeclStepWithUserAxiomsModeSource (mode : CheckMode)
    (ev : Evidences .source)
    (p : Nat × FEnv .source × Array (PendingCheck .source))
    (pd : Declaration .source) (s : CState .source) :
    Except (CheckError .source × Nat)
      ((Nat × FEnv .source × Array (PendingCheck .source)) × CState .source) :=
  annotDeclStepWithUserAxioms mode ev p pd s

@[noinline] def annotConstantValCModeSource (mode : CheckMode) (fe : FEnv .source)
    (cv : ConstantVal .source) (s : CState .source) :
    Except (CheckError .source) ((ConstantVal .source × Expr .source) × CState .source) :=
  annotConstantValC mode fe cv s

@[noinline] def annotValueCModeSource (mode : CheckMode) (fe : FEnv .source)
    (cv : ConstantVal .source) (value : Expr .source) (s : CState .source) :
    Except (CheckError .source) ((ConstantVal .source × Expr .source × Expr .source) × CState .source) :=
  annotValueC mode fe cv value s

set_option warn.classDefReducibility false in
@[noinline] def coreKnotIModeSource (mode : CheckMode) (fe : FEnv .source) (fuel : Nat) :
    CoreFnsI .source :=
  coreKnotI mode fe fuel

set_option warn.classDefReducibility false in
@[noinline] def coreKnotIVerifiedSource (fe : FEnv .source) (fuel : Nat) :
    CoreFnsI .source :=
  coreKnotI .verified fe fuel

@[noinline] def checkPendingVerifiedSource (fe : FEnv .source)
    (pc : PendingCheck .source) (s : CState .source) :
    Except (CheckError .source) (Unit × CState .source) :=
  checkPending .verified fe pc s

@[noinline] def checkPendingListVerifiedSource (fe : FEnv .source)
    (pcs : List (PendingCheck .source)) (core : CoreConfig := {}) :
    Except (CheckError .source × Nat) Unit :=
  checkPendingList .verified fe pcs core

@[noinline] def annotPwPiISource (r : CoreFnsI .source) (fe : FEnv .source)
    (depth : Nat) (body' : Expr .source) : CheckCM .source PropWhen :=
  annotPwPiI r fe depth body'

@[noinline] def annotPwLamISource (r : CoreFnsI .source) (fe : FEnv .source)
    (depth : Nat) (body' : Expr .source) : CheckCM .source PropWhen :=
  annotPwLamI r fe depth body'

@[noinline] def fastWhnfCoreSource (fe : FEnv .source) (fuel : Nat) (c : Bool)
    (d : Nat) (e : Expr .source) : CheckCM .source (Expr .source) :=
  fastWhnfCore .verified fe (natLitSupportedF fe) (strLitSupportedF fe) fuel c d e

@[noinline] def fastDefeqSource (fe : FEnv .source) (fuel : Nat) (d : Nat)
    (a b : Expr .source) : CheckCM .source Bool :=
  fastDefeq .verified fe (natLitSupportedF fe) (strLitSupportedF fe) fuel d a b

@[noinline] def fastInferSource (fe : FEnv .source) (fuel : Nat) (d : Nat)
    (e : Expr .source) : CheckCM .source (Expr .source) :=
  fastInfer .verified fe (natLitSupportedF fe) (strLitSupportedF fe) fuel d e

end Ix.KernelCheck.CachedEntrySource

end
