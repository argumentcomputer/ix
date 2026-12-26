module

public import IxCK.Kernel.Model.JudgeRulesCore
public import IxCK.Kernel.Model.DeclIndJ
import IxCK.Kernel.Model.Inductives.DeclNative
public import IxCK.Kernel.Model.Inductives.DeclRecTwin
import IxCK.Kernel.Semantics.Inductives.DeclNativeExtJ

public section

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo Declaration)

universe w
variable {V : Type w} [SetTheory V]
variable {μ : CheckMode}

/-! ## The modeled inductive route over derivations -/

/-- **A modeled block, over derivations**: the restated record at `rulesJ` gives
the two facts `foldRules` asks of the inductive kind. -/
theorem modeledStep_rulesJ {env env₂ : Env md} {block : List (ConstantInfo md)}
    (mp : EnvModelM V μ env) (hE : EtaFamiliesClosed env)
    (h : DeclIndRunJ rulesJ env block env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ mp₂ : EnvModelM V μ env₂, ModelExt mp mp₂ :=
  declIndStepJ judgeFrames_rulesJ (fun m => judgeSound_rulesJ_of m) mp hE h

/-- **The fold at the derivation package, every inductive block modeled**:
`foldRules` with its inductive step discharged by `modeledStep_rulesJ`. -/
theorem foldRulesModeled {env env' : Env md} {ds : List (Declaration md)} :
    DeclsRunJ rulesJ (fun e b _ e₂ => DeclIndRunJ rulesJ e b e₂)
      env ds env' →
    EnvModelT V μ env → EnvModelT V μ env' :=
  foldRules (fun {_} mp _ hE {_ _ _} h => modeledStep_rulesJ mp hE h)


/-! ## The native route over derivations, and the fold over both routes -/

/-- **A native block, over derivations**: the restated native record at `rulesJ`
gives the two facts `foldRules` asks of the inductive kind, at a model whose stored
theorem values are read. -/
theorem nativeStep_rulesJ {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    {p₀ : Ix.Kernel.NativeParts md} (mp : EnvModelM V μ env) (hT : ThmValOk mp)
    (hE : EtaFamiliesClosed env) (hdp : Ix.Kernel.nativeParts? nP block = some p₀)
    (h : DeclNativeRunJ rulesJ env p₀ env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ mp₂ : EnvModelM V μ env₂, ModelExt mp mp₂ := by
  refine ⟨declNativeRunJ_etaClosed hE h, ?_⟩
  obtain ⟨mp₂, hext⟩ := declNativeJ judgeFrames_rulesJ (fun m => judgeSound_rulesJ_of m)
    judgeInv_rulesJ (fun m φ => sortClaim_rulesJ_of m φ) mp hE hdp h
  exact ⟨mp₂, hext hT⟩

/-- **A native block without its recursor record, over derivations**: the
recursor-less record at `rulesJ` gives the two facts `foldRules` asks of the
inductive kind, at a model whose stored theorem values are read. -/
theorem nativeNoRecStep_rulesJ {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    {p₀ : Ix.Kernel.NativeParts md} (mp : EnvModelM V μ env) (hT : ThmValOk mp)
    (hE : EtaFamiliesClosed env) (hdp : nativePartsNoRec? nP block = some p₀)
    (h : DeclNativeNoRecRunJ rulesJ env p₀ env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ mp₂ : EnvModelM V μ env₂, ModelExt mp mp₂ := by
  refine ⟨declNativeNoRecRunJ_etaClosed hE h, ?_⟩
  obtain ⟨mp₂, hext⟩ := declNativeNoRecJ judgeFrames_rulesJ (fun m => judgeSound_rulesJ_of m)
    judgeInv_rulesJ (fun m φ => sortClaim_rulesJ_of m φ) mp hE hdp h
  exact ⟨mp₂, hext hT⟩

/-- **A twin recursor block, over derivations**: the twin recursor record at `rulesJ`
gives the two facts `foldRules` asks of the inductive kind. -/
theorem twinStep_rulesJ {env env₂ : Env md} {block : List (ConstantInfo md)}
    (mp : EnvModelM V μ env) (hE : EtaFamiliesClosed env)
    (h : DeclRecTwinRunJ rulesJ env block env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ mp₂ : EnvModelM V μ env₂, ModelExt mp mp₂ :=
  ⟨declRecTwinRunJ_etaClosed hE h,
    declRecTwinJ judgeFrames_rulesJ (fun m => judgeSound_rulesJ_of m) mp h⟩

/-- **The fold at the derivation package over the inductive routes** (`IndRoutesJ`):
every inductive block takes the native route at the parts the recogniser reads off
it (`nativeStep_rulesJ`), the modeled route (`modeledStep_rulesJ`), the native
route without a recursor record (`nativeNoRecStep_rulesJ`), or the twin recursor
route (`twinStep_rulesJ`). -/
theorem foldRulesRoutes {env env' : Env md} {ds : List (Declaration md)} :
    DeclsRunJ rulesJ (IndRoutesJ rulesJ) env ds env' →
    EnvModelT V μ env → EnvModelT V μ env' :=
  foldRules fun {_} mp hT hE {_ _ _} h => by
    rcases h with ⟨p₀, hdp, hN⟩ | hM | ⟨p₀, hdp, hN⟩ | hT'
    · exact nativeStep_rulesJ mp hT hE hdp hN
    · exact modeledStep_rulesJ mp hE hM
    · exact nativeNoRecStep_rulesJ mp hT hE hdp hN
    · exact twinStep_rulesJ mp hE hT'

end Ix.Kernel.Model
