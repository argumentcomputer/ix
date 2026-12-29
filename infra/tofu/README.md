# IxDE 0.7 Out-of-TCB OpenTofu Account Bootstrap (`infra/tofu`)

This directory contains the **one-time, out-of-TCB static AWS account bootstrap**
for IxDE 0.7 (Gate G5b, `docs/0.7-ixde-plan.md` §7.3).

All hot-plane compute provisioning (`CreateFleet` sweeps, crash-safe `E9 23` WAL
adoption across AWS's 8-hour `ClientToken` expiry, `Stop`-lane emergency
termination at 0 budget, S3 `IxStore v10` `64 B` `B2M16` CAS conditional writes,
and `CostExplorer` `E9 22` reconciliation) is owned by pure-Lean **`IxDE.Infra.Aws`** under
the formal **`IxDE.Infra`** specification — **not** by OpenTofu state.

## Architecture & Security Invariants

| File | Responsibility | Key Security / Cost Invariant |
| --- | --- | --- |
| `backend.tf` | OpenTofu `>= 1.10`, `hashicorp/aws ~> 6.45`, S3 backend | **`use_lockfile = true`** native S3 `.tflock` locking — **zero DynamoDB**, zero local plaintext `.tfstate`! |
| `member_account.tf` | Dedicated AWS Organizations OU + member account + `IxdeActuatorRole` | **Dedicated member account is mandatory** because AWS Organizations SCPs **never** apply to the management/payer account! |
| `scp.tf` | Organizations SCPs attached to the member account | Enforces encrypted EBS, IMDSv2, approved regions/families, plus Budget-Action `Deny ec2:RunInstances` SCP that preserves the **`Stop`/`Terminate` lane**. |
| `vpc_ssm.tf` | Dedicated VPC, S3/SSM/KMS/STS endpoints, KMS CMK, default launch template | **ZERO public port 22 (`0.0.0.0/0`)**, zero static SSH keys, zero `AcceptEnv GH_TOKEN`, account-wide EBS encryption + IMDSv2 defaults, SSM Session Manager + Tailscale only. |
| `s3_cas.tf` | `IxStore v10` CAS bucket + Nix/Lake binary cache bucket | Block Public Access, SSE-KMS, TLS-only, Object Lock restricted **strictly** to `v10/epochs/` (+ 90d Glacier IR), 21d TTL on `v10/cache/`, 1d multipart abort, **never Object-Lock mutable Git refs**. |
| `forgejo.tf` | Private Graviton `t4g.medium` Forgejo (`SHA-256` + `reftable`) | Private subnet (Tailscale/SSM only), KMS-encrypted `gp3` data volume, daily DLM EBS snapshots (14d retention), encrypted non-Object-Locked S3 cold mirror. |
| `reaper_budget.tf` + `lambda/reaper.py` | 80%/100% AWS Budget Action + 10-min EventBridge Lambda reaper | 100% spend attaches `Deny ec2:RunInstances` IAM policy automatically (preserving `Stop`/`Terminate`); 10-min Lambda reaps expired `ixde:ExpiresAt` & orphaned `ixde:ManagedBy=ixde` boxes and expired Capacity Reservations. |
| `runs_on.tf` | Wrapped `runs-on/runs-on/aws//modules/flex` `v3.6.0` | Uses least-privilege **`IxdeRunsOnDeployer`** + permission boundary — **zero `OrganizationAccountAccessRole`**, `ssh_allowed = false`, `runner_max_runtime = 720`. |

## Secret Hygiene

- **NEVER** commit `.tfvars` files containing license keys, Tailscale auth keys,
  or account credentials.
- Supply `runs_on_license_key` strictly via `TF_VAR_runs_on_license_key` (for
  example from `sops-nix`).
- Store Tailscale enrollment keys in AWS SSM Parameter Store (`SecureString` at
  `var.tailscale_auth_key_ssm_param`).
- Supply S3 backend configuration via `-backend-config` at `tofu init` time.

## Validation & Usage (Never Run Live Apply From CI/Tests)

```bash
cd infra/tofu
tofu fmt -check -recursive
tofu init -backend=false
tofu validate
```

For real operator account bootstrap (with AWS credentials targeting the dedicated
member account and a remote encrypted S3 state bucket):

```bash
tofu init \
  -backend-config="bucket=<your-state-bucket>" \
  -backend-config="key=ixde/bootstrap/terraform.tfstate" \
  -backend-config="region=us-east-1"
tofu plan -var="ixde_member_account_id=<12-digit-member-account-id>"
```
