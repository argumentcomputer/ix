import IxDE.IxonData.Schema

/-!
# `IxDE.IxonData.Schemas` — Canonical IxDE 0.7 Schemas (`IxDE.RepoConfig` & `IxDE.Infra.Bundle`)

Defines the concrete pure-data schemas specified in `docs/0.7-ixde-plan.md` (§5.3, §7.1, §7.3)
and `ixde-scout-terraform.md` (§4) with Lean-style structure defaults:
1. **`IxDE.RepoConfig`**: Hybrid 3B Git-Diet repo manifest (SHA-256 + `reftable`,
   `inlineProofs := .anchored`, `≤ 64 KiB` metadata / `≤ 600 KiB` milestone `CertiWHIR`,
   pinned `envRoot`/`ixnsRoot`, `AMSD4` boundary roots).
2. **`IxDE.Infra.Bundle`**: Functional DevOps compute/storage/cost control plane
   (`NetSpec`, `CostPolicy`, `EbsSpec`, `KernelTuning`, `FleetSpec`, `StorageSpec`,
   `CiRunnerSpec`, Cedar policy binding, `u64` cents `hardCapCents`, `Stop`-lane bypass).

Zero JSON, zero `partial`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxonData.Schemas

/-! ## `IxDE.RepoConfig` Schema Family -/

def gitObjectFormatSpec : InductiveSpec := {
  name := "IxDE.GitObjectFormat"
  ctors := [{ name := "sha256" }, { name := "sha1" }]
}

def gitRefFormatSpec : InductiveSpec := {
  name := "IxDE.GitRefFormat"
  ctors := [{ name := "reftable" }, { name := "files" }]
}

def inlineProofPolicySpec : InductiveSpec := {
  name := "IxDE.InlineProofPolicy"
  ctors := [{ name := "anchored" }, { name := "all" }, { name := "none" }]
}

def repoConfigSpec : StructSpec := {
  name := "IxDE.RepoConfig"
  fields := [
    { name := "name", ty := .string },
    { name := "gitFormat", ty := .named "IxDE.GitObjectFormat",
      default? := some (.ctorVal "IxDE.GitObjectFormat" "sha256" []) },
    { name := "refFormat", ty := .named "IxDE.GitRefFormat",
      default? := some (.ctorVal "IxDE.GitRefFormat" "reftable" []) },
    { name := "inlineProofs", ty := .named "IxDE.InlineProofPolicy",
      default? := some (.ctorVal "IxDE.InlineProofPolicy" "anchored" []) },
    { name := "inlineMetadataMaxBytes", ty := .nat, default? := some (.nat 65536) },
    { name := "inlineProofMaxBytes", ty := .nat, default? := some (.nat 614400) },
    { name := "envRoot", ty := .option .address, default? := some (.option .address none) },
    { name := "ixnsRoot", ty := .option .address, default? := some (.option .address none) },
    { name := "trustedRoots", ty := .list .address, default? := some (.list .address []) },
    { name := "boundaryPaths", ty := .array .string,
      default? := some (.array .string [.string "flake.nix", .string "Cargo.toml", .string "docs/claims.md"]) }
  ]
}

/-! ## `IxDE.Infra.Bundle` Schema Family (from `docs/0.7-ixde-plan.md` §7.3 & `ixde-scout-terraform.md` §4) -/

def projectIdSpec : InductiveSpec := {
  name := "IxDE.Infra.ProjectId"
  ctors := [{ name := "ix" }, { name := "ixde" }, { name := "truthlib" }]
}

def deletionPolicySpec : InductiveSpec := {
  name := "IxDE.Infra.DeletionPolicy"
  ctors := [{ name := "delete" }, { name := "orphan" }]
}

def ssmTailscaleOptsSpec : StructSpec := {
  name := "IxDE.Infra.SsmTailscaleOpts"
  fields := [
    { name := "deviceCert", ty := .address }
  ]
}

def accessModeSpec : InductiveSpec := {
  name := "IxDE.Infra.AccessMode"
  ctors := [
    { name := "ssmAndTailscale", argTys := [.named "IxDE.Infra.SsmTailscaleOpts"] },
    { name := "ssmOnly", argTys := [] }
  ]
}

def netSpecStruct : StructSpec := {
  name := "IxDE.Infra.NetSpec"
  fields := [
    { name := "access", ty := .named "IxDE.Infra.AccessMode",
      default? := some (.ctorVal "IxDE.Infra.AccessMode" "ssmOnly" []) },
    { name := "allowedInbound", ty := .array .nat, default? := some (.array .nat []) },
    { name := "enforceImdsV2", ty := .bool, default? := some (.bool true) },
    { name := "publicIp", ty := .bool, default? := some (.bool false) }
  ]
}

def stopBehaviorSpec : InductiveSpec := {
  name := "IxDE.Infra.StopBehavior"
  ctors := [{ name := "stopAndAlert" }, { name := "terminate" }]
}

def reconcileOptsSpec : StructSpec := {
  name := "IxDE.Infra.ReconcileOpts"
  fields := [
    { name := "everyHours", ty := .nat, default? := some (.nat 6) },
    { name := "maxDriftPct", ty := .nat, default? := some (.nat 5) }
  ]
}

def reconcileModeSpec : InductiveSpec := {
  name := "IxDE.Infra.ReconcileMode"
  ctors := [
    { name := "costExplorerAndCur", argTys := [.named "IxDE.Infra.ReconcileOpts"] },
    { name := "costExplorerOnly", argTys := [] }
  ]
}

def costPolicySpec : StructSpec := {
  name := "IxDE.Infra.CostPolicy"
  fields := [
    { name := "hardCapCents", ty := .nat },
    { name := "warnPct", ty := .nat, default? := some (.nat 75) },
    { name := "idleReapMin", ty := .nat, default? := some (.nat 90) },
    { name := "maxLeaseHours", ty := .nat, default? := some (.nat 12) },
    { name := "maxKeepaliveMin", ty := .nat, default? := some (.nat 240) },
    { name := "stopOnCapHit", ty := .named "IxDE.Infra.StopBehavior",
      default? := some (.ctorVal "IxDE.Infra.StopBehavior" "stopAndAlert" []) },
    { name := "priceTableAddr", ty := .address },
    { name := "reconcileMode", ty := .named "IxDE.Infra.ReconcileMode",
      default? := some (.ctorVal "IxDE.Infra.ReconcileMode" "costExplorerOnly" []) },
    { name := "stopLaneBypass", ty := .bool, default? := some (.bool true) }
  ]
}

def cedarPolicyOptsSpec : StructSpec := {
  name := "IxDE.Infra.CedarPolicyOpts"
  fields := [
    { name := "policyAddr", ty := .address },
    { name := "requireEncryptedEbs", ty := .bool, default? := some (.bool true) }
  ]
}

def iamPolicySpec : InductiveSpec := {
  name := "IxDE.Infra.IamPolicy"
  ctors := [
    { name := "cedarChecked", argTys := [.named "IxDE.Infra.CedarPolicyOpts"] }
  ]
}

def fleetRoleSpec : InductiveSpec := {
  name := "IxDE.Infra.FleetRole"
  ctors := [{ name := "xeonBuild" }, { name := "cleanroomBench" }, { name := "gpuBlackwell" }]
}

def reserveOptsSpec : StructSpec := {
  name := "IxDE.Infra.ReserveOpts"
  fields := [
    { name := "useOpenFirst", ty := .bool, default? := some (.bool true) },
    { name := "maxReserveDays", ty := .nat, default? := some (.nat 3) }
  ]
}

def marketModeSpec : InductiveSpec := {
  name := "IxDE.Infra.MarketMode"
  ctors := [
    { name := "onDemand", argTys := [] },
    { name := "spot", argTys := [] },
    { name := "onDemandOrReservation", argTys := [.named "IxDE.Infra.ReserveOpts"] }
  ]
}

def nixosAmiOptsSpec : StructSpec := {
  name := "IxDE.Infra.NixosAmiOpts"
  fields := [{ name := "closureAddr", ty := .address }]
}

def dlamiOptsSpec : StructSpec := {
  name := "IxDE.Infra.DlamiOpts"
  fields := [
    { name := "baseFilter", ty := .string },
    { name := "cudaMajor", ty := .nat, default? := some (.nat 13) },
    { name := "nixProfileAddr", ty := .address }
  ]
}

def imageSpec : InductiveSpec := {
  name := "IxDE.Infra.ImageSpec"
  ctors := [
    { name := "nixosAmi", argTys := [.named "IxDE.Infra.NixosAmiOpts"] },
    { name := "dlamiLayered", argTys := [.named "IxDE.Infra.DlamiOpts"] }
  ]
}

def ebsKindSpec : InductiveSpec := {
  name := "IxDE.Infra.EbsKind"
  ctors := [{ name := "gp3" }, { name := "io2" }]
}

def ebsSpecStruct : StructSpec := {
  name := "IxDE.Infra.EbsSpec"
  fields := [
    { name := "sizeGiB", ty := .nat, default? := some (.nat 256) },
    { name := "kind", ty := .named "IxDE.Infra.EbsKind",
      default? := some (.ctorVal "IxDE.Infra.EbsKind" "gp3" []) },
    { name := "encrypted", ty := .bool, default? := some (.bool true) },
    { name := "kmsAlias", ty := .option .string, default? := some (.option .string none) }
  ]
}

def shutdownActionSpec : InductiveSpec := {
  name := "IxDE.Infra.ShutdownAction"
  ctors := [{ name := "stop" }, { name := "terminate" }]
}

def fleetSpecStruct : StructSpec := {
  name := "IxDE.Infra.FleetSpec"
  fields := [
    { name := "name", ty := .named "IxDE.Infra.FleetRole" },
    { name := "types", ty := .array .string },
    { name := "regions", ty := .array .string },
    { name := "market", ty := .named "IxDE.Infra.MarketMode",
      default? := some (.ctorVal "IxDE.Infra.MarketMode" "onDemand" []) },
    { name := "image", ty := .named "IxDE.Infra.ImageSpec" },
    { name := "rootEbs", ty := .named "IxDE.Infra.EbsSpec" },
    { name := "shutdown", ty := .named "IxDE.Infra.ShutdownAction",
      default? := some (.ctorVal "IxDE.Infra.ShutdownAction" "stop" []) },
    { name := "deletionPolicy", ty := .named "IxDE.Infra.DeletionPolicy",
      default? := some (.ctorVal "IxDE.Infra.DeletionPolicy" "delete" []) },
    { name := "net", ty := .named "IxDE.Infra.NetSpec" },
    { name := "cost", ty := .named "IxDE.Infra.CostPolicy" }
  ]
}

def objectLockSpec : InductiveSpec := {
  name := "IxDE.Infra.ObjectLock"
  ctors := [
    { name := "none", argTys := [] },
    { name := "governanceDays", argTys := [.nat] }
  ]
}

def tieringSpec : InductiveSpec := {
  name := "IxDE.Infra.Tiering"
  ctors := [
    { name := "intelligent", argTys := [] },
    { name := "standardToIA", argTys := [.nat] },
    { name := "standardToGlacierIR", argTys := [.nat] }
  ]
}

def casRuleSpec : StructSpec := {
  name := "IxDE.Infra.CasRule"
  fields := [
    { name := "prefix", ty := .string },
    { name := "objectLock", ty := .named "IxDE.Infra.ObjectLock",
      default? := some (.ctorVal "IxDE.Infra.ObjectLock" "none" []) },
    { name := "tiering", ty := .named "IxDE.Infra.Tiering",
      default? := some (.ctorVal "IxDE.Infra.Tiering" "intelligent" []) },
    { name := "expireDays", ty := .option .nat, default? := some (.option .nat none) }
  ]
}

def s3CasSpec : StructSpec := {
  name := "IxDE.Infra.S3CasSpec"
  fields := [
    { name := "bucket", ty := .string },
    { name := "region", ty := .string, default? := some (.string "us-east-1") },
    { name := "kmsAlias", ty := .string, default? := some (.string "alias/ixde") },
    { name := "blockPublic", ty := .bool, default? := some (.bool true) },
    { name := "rules", ty := .array (.named "IxDE.Infra.CasRule"),
      default? := some (.array (.named "IxDE.Infra.CasRule") []) },
    { name := "abortMultipartDays", ty := .nat, default? := some (.nat 1) },
    { name := "deletionPolicy", ty := .named "IxDE.Infra.DeletionPolicy",
      default? := some (.ctorVal "IxDE.Infra.DeletionPolicy" "orphan" []) }
  ]
}

def forgejoOptsSpec : StructSpec := {
  name := "IxDE.Infra.ForgejoOpts"
  fields := [
    { name := "version", ty := .string, default? := some (.string "10.x") },
    { name := "instanceType", ty := .string, default? := some (.string "t4g.medium") },
    { name := "volumeGiB", ty := .nat, default? := some (.nat 200) },
    { name := "encrypted", ty := .bool, default? := some (.bool true) },
    { name := "snapshotDailyKeep", ty := .nat, default? := some (.nat 14) }
  ]
}

def gitHostSpec : StructSpec := {
  name := "IxDE.Infra.GitHostSpec"
  fields := [
    { name := "forgejo", ty := .named "IxDE.Infra.ForgejoOpts" },
    { name := "inlineMaxKiB", ty := .nat, default? := some (.nat 64) }
  ]
}

def storageItemSpec : InductiveSpec := {
  name := "IxDE.Infra.StorageItem"
  ctors := [
    { name := "s3Cas", argTys := [.named "IxDE.Infra.S3CasSpec"] },
    { name := "gitHost", argTys := [.named "IxDE.Infra.GitHostSpec"] }
  ]
}

def infraBundleSpec : StructSpec := {
  name := "IxDE.Infra.Bundle"
  fields := [
    { name := "accountId", ty := .string },
    { name := "project", ty := .named "IxDE.Infra.ProjectId",
      default? := some (.ctorVal "IxDE.Infra.ProjectId" "ix" []) },
    { name := "regions", ty := .array .string,
      default? := some (.array .string [.string "us-east-1"]) },
    { name := "iamPolicy", ty := .named "IxDE.Infra.IamPolicy" },
    { name := "fleets", ty := .array (.named "IxDE.Infra.FleetSpec") },
    { name := "storage", ty := .array (.named "IxDE.Infra.StorageItem"),
      default? := some (.array (.named "IxDE.Infra.StorageItem") []) },
    { name := "labels", ty := .list (.prod .string .string),
      default? := some (.list (.prod .string .string) []) },
    { name := "budgetDeltaCents", ty := .int, default? := some (.int 0) },
    { name := "extraSeed", ty := .byteArray, default? := some (.byteArray ByteArray.empty) }
  ]
}

/-- Complete built-in `SchemaEnv` containing both `IxDE.RepoConfig` and `IxDE.Infra.Bundle`
and all supporting sub-schemas. -/
def builtinEnv : SchemaEnv :=
  SchemaEnv.empty
    -- RepoConfig family
    |>.addInduct gitObjectFormatSpec
    |>.addInduct gitRefFormatSpec
    |>.addInduct inlineProofPolicySpec
    |>.addStruct repoConfigSpec
    -- Infra.Bundle family
    |>.addInduct projectIdSpec
    |>.addInduct deletionPolicySpec
    |>.addStruct ssmTailscaleOptsSpec
    |>.addInduct accessModeSpec
    |>.addStruct netSpecStruct
    |>.addInduct stopBehaviorSpec
    |>.addStruct reconcileOptsSpec
    |>.addInduct reconcileModeSpec
    |>.addStruct costPolicySpec
    |>.addStruct cedarPolicyOptsSpec
    |>.addInduct iamPolicySpec
    |>.addInduct fleetRoleSpec
    |>.addStruct reserveOptsSpec
    |>.addInduct marketModeSpec
    |>.addStruct nixosAmiOptsSpec
    |>.addStruct dlamiOptsSpec
    |>.addInduct imageSpec
    |>.addInduct ebsKindSpec
    |>.addStruct ebsSpecStruct
    |>.addInduct shutdownActionSpec
    |>.addStruct fleetSpecStruct
    |>.addInduct objectLockSpec
    |>.addInduct tieringSpec
    |>.addStruct casRuleSpec
    |>.addStruct s3CasSpec
    |>.addStruct forgejoOptsSpec
    |>.addStruct gitHostSpec
    |>.addInduct storageItemSpec
    |>.addStruct infraBundleSpec

end IxDE.IxonData.Schemas
