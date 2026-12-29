# Typed, validated inputs for the IxDE 0.7 out-of-TCB OpenTofu bootstrap.
# ZERO hardcoded secrets, ZERO 0.0.0.0/0 port-22 SSH variables.

variable "aws_region" {
  type        = string
  description = "Primary AWS region for the IxDE member account bootstrap."
  default     = "us-east-1"

  validation {
    condition     = can(regex("^[a-z]{2}-[a-z]+-[0-9]+$", var.aws_region))
    error_message = "aws_region must be a valid AWS region (e.g., us-east-1)."
  }
}

variable "allowed_regions" {
  type        = list(string)
  description = "Allowlist of AWS regions enforced by Organizations SCP and Cedar policy."
  default     = ["us-east-1", "us-east-2", "us-west-2"]

  validation {
    condition     = length(var.allowed_regions) > 0 && alltrue([for r in var.allowed_regions : can(regex("^[a-z]{2}-[a-z]+-[0-9]+$", r))])
    error_message = "allowed_regions must be a non-empty list of valid AWS regions."
  }
}

variable "allowed_instance_families" {
  type        = list(string)
  description = "Allowlist of EC2 instance types permitted by the member-account SCP."
  default = [
    "t4g.medium",
    "r8i.4xlarge",
    "r8i.16xlarge",
    "g6e.2xlarge",
    "g7e.8xlarge",
    "g7e.24xlarge",
  ]

  validation {
    condition     = length(var.allowed_instance_families) > 0
    error_message = "allowed_instance_families must be non-empty."
  }
}

variable "create_member_account" {
  type        = bool
  description = "Set true during initial AWS Organizations bootstrap to create the dedicated IxDE member account."
  default     = false
}

variable "ixde_member_account_name" {
  type        = string
  description = "Name for the dedicated AWS Organizations member account."
  default     = "ixde-compute"
}

variable "ixde_member_account_email" {
  type        = string
  description = "Unique root email for the dedicated AWS Organizations member account (required when create_member_account = true)."
  default     = null

  validation {
    condition     = !var.create_member_account || (var.ixde_member_account_email != null && length(trimspace(var.ixde_member_account_email)) > 3)
    error_message = "ixde_member_account_email is required when create_member_account = true."
  }
}

variable "ixde_member_account_id" {
  type        = string
  description = "12-digit AWS account ID of the dedicated IxDE member account (distinct from the management/payer account so SCPs apply!)."
  default     = null

  validation {
    condition     = var.ixde_member_account_id == null || can(regex("^[0-9]{12}$", var.ixde_member_account_id))
    error_message = "ixde_member_account_id must be a 12-digit AWS account ID."
  }
}

variable "ixde_bootstrap_role_name" {
  type        = string
  description = "Scoped bootstrap role name in the dedicated IxDE member account."
  default     = "IxdeInfraBootstrap"

  validation {
    condition     = var.ixde_bootstrap_role_name != "OrganizationAccountAccessRole"
    error_message = "Full-Admin OrganizationAccountAccessRole is forbidden; use a scoped bootstrap role."
  }
}

variable "actuator_trusted_principal_arns" {
  type        = list(string)
  description = "Explicit non-empty IAM principal ARNs authorized to assume IxdeActuatorRole (e.g., operator SSO role or CI OIDC role; no :root fallback)."
  default     = []
}

variable "budget_emergency_scp_attached" {
  type        = bool
  description = "When true, attaches the hard Deny ec2:RunInstances / CreateFleet SCP to the IxDE member account (Stop/Terminate stay allowed!)."
  default     = false
}

variable "vpc_cidr" {
  type        = string
  description = "CIDR block for the dedicated IxDE VPC."
  default     = "10.70.0.0/16"
}

variable "private_subnet_cidrs" {
  type        = list(string)
  description = "Private subnet CIDRs for SSM/Tailscale-only compute and Forgejo (no public SSH)."
  default     = ["10.70.16.0/20", "10.70.32.0/20"]
}

variable "public_subnet_cidrs" {
  type        = list(string)
  description = "Public subnet CIDRs strictly for NAT gateway / RunsOn egress (zero port 22)."
  default     = ["10.70.0.0/24", "10.70.1.0/24"]
}

variable "bucket_name_prefix" {
  type        = string
  description = "Globally unique lowercase prefix for IxStore v10 CAS, binary cache, and Forgejo mirror S3 buckets."
  default     = "ixde-v10"

  validation {
    condition     = can(regex("^[a-z0-9][a-z0-9-]{2,36}$", var.bucket_name_prefix))
    error_message = "bucket_name_prefix must be 3-37 lowercase alphanumeric/hyphen characters."
  }
}

variable "cas_object_lock_retention_days" {
  type        = number
  description = "Default Governance retention in days for immutable v10/epochs/ objects (applied per-object only, NEVER to mutable Git refs)."
  default     = 90

  validation {
    condition     = var.cas_object_lock_retention_days >= 1
    error_message = "cas_object_lock_retention_days must be >= 1."
  }
}

variable "cas_cache_ttl_days" {
  type        = number
  description = "Expiration TTL in days for disposable v10/cache/ objects."
  default     = 21
}

variable "tailscale_auth_key_ssm_param" {
  type        = string
  description = "SSM Parameter Store SecureString path holding an ephemeral/tagged Tailscale auth key (never hardcoded in HCL)."
  default     = "/ixde/tailscale/auth-key"
}

variable "forgejo_enabled" {
  type        = bool
  description = "Provision the private encrypted Graviton t4g.medium Forgejo (SHA-256 + reftable) host."
  default     = true
}

variable "forgejo_domain" {
  type        = string
  description = "Private Tailscale MagicDNS hostname for Forgejo."
  default     = "git.ixde.ts.net"
}

variable "forgejo_data_volume_gib" {
  type        = number
  description = "Size in GiB of the KMS-encrypted gp3 EBS data volume for Forgejo repositories."
  default     = 100
}

variable "monthly_budget_limit_usd" {
  type        = number
  description = "Hard monthly USD budget limit enforced by AWS Budget Action (80% alert + 100% IAM-deny)."
  default     = 500

  validation {
    condition     = var.monthly_budget_limit_usd > 0
    error_message = "monthly_budget_limit_usd must be positive."
  }
}

variable "budget_alert_emails" {
  type        = list(string)
  description = "Email addresses notified at 80% forecasted/actual spend and 100% Budget Action trigger."
  default     = []
}

variable "reaper_orphan_grace_minutes" {
  type        = number
  description = "Grace period (minutes) before the 10-min EventBridge Lambda reaps an instance missing mandatory ixde:ExpiresAt / ixde:LeaseId tags."
  default     = 15
}

# RunsOn v3.6.0 wrapper inputs (off by default; zero hardcoded license key!).
variable "runs_on_enabled" {
  type        = bool
  description = "Deploy the RunsOn v3.6.0 flex control plane using the least-privilege IxdeRunsOnDeployer role."
  default     = false
}

variable "runs_on_aws_account_id" {
  type        = string
  description = "12-digit dedicated AWS member account ID for RunsOn."
  default     = null

  validation {
    condition     = var.runs_on_aws_account_id == null ? !var.runs_on_enabled : can(regex("^[0-9]{12}$", var.runs_on_aws_account_id))
    error_message = "runs_on_aws_account_id must be a 12-digit AWS account ID when runs_on_enabled = true."
  }
}

variable "runs_on_deployer_role_name" {
  type        = string
  description = "Least-privilege IAM role name assumed to deploy RunsOn (NEVER OrganizationAccountAccessRole!)."
  default     = "IxdeRunsOnDeployer"

  validation {
    condition     = var.runs_on_deployer_role_name != "OrganizationAccountAccessRole"
    error_message = "OrganizationAccountAccessRole is forbidden; use IxdeRunsOnDeployer."
  }
}

variable "runs_on_deployer_trusted_arns" {
  type        = list(string)
  description = "Explicit non-empty IAM principal ARNs allowed to assume IxdeRunsOnDeployer (no :root fallback)."
  default     = []
}

variable "runs_on_runtime_role_names" {
  type        = list(string)
  description = "Runtime `runs-on-*` / `ixde-runs-on-*` IAM role names covered by the 100% AWS Budget Action alongside automatic Emergency SCP."
  default     = []

  validation {
    condition = alltrue([
      for r in var.runs_on_runtime_role_names :
      startswith(r, "runs-on-") || startswith(r, "ixde-runs-on-")
    ])
    error_message = "runs_on_runtime_role_names entries must start with 'runs-on-' or 'ixde-runs-on-'."
  }
}

variable "runs_on_github_organization" {
  type        = string
  description = "GitHub organization served by RunsOn."
  default     = null

  validation {
    condition     = !var.runs_on_enabled || try(length(trimspace(var.runs_on_github_organization)) > 0, false)
    error_message = "runs_on_github_organization must be non-empty when runs_on_enabled = true."
  }
}

variable "runs_on_license_key" {
  type        = string
  description = "RunsOn license key supplied strictly via TF_VAR_runs_on_license_key (e.g. sops-nix secret; never commit to Git)."
  default     = null
  sensitive   = true

  validation {
    condition     = !var.runs_on_enabled || try(length(trimspace(var.runs_on_license_key)) > 0, false)
    error_message = "runs_on_license_key must be supplied via TF_VAR_runs_on_license_key when runs_on_enabled = true."
  }
}

variable "runs_on_email" {
  type        = string
  description = "Alert email for RunsOn notifications and cost reports."
  default     = null

  validation {
    condition     = !var.runs_on_enabled || try(length(trimspace(var.runs_on_email)) > 0, false)
    error_message = "runs_on_email must be non-empty when runs_on_enabled = true."
  }
}

variable "runs_on_app_size" {
  type        = string
  description = "RunsOn Fargate worker preset: small, medium, high, or xhigh."
  default     = "small"
}

variable "runs_on_app_budget_daily_usd" {
  type        = number
  description = "Daily AWS Budget threshold in USD for the RunsOn stack."
  default     = 10
}
