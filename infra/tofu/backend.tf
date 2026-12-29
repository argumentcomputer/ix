# Out-of-TCB One-Time Account Bootstrap for IxDE 0.7 (OpenTofu >= 1.10).
#
# Native S3 state locking (`use_lockfile = true`) eliminates DynamoDB completely.
# Bucket/key/region values are supplied via `-backend-config` at `tofu init` time
# so zero account IDs, bucket names, or secrets are hardcoded in Git.

terraform {
  required_version = ">= 1.10.0"

  required_providers {
    aws = {
      source  = "hashicorp/aws"
      version = "~> 6.45"
    }
    archive = {
      source  = "hashicorp/archive"
      version = "~> 2.7"
    }
  }

  backend "s3" {
    # Native OpenTofu S3 conditional-write `.tflock` locking — ZERO DynamoDB!
    use_lockfile = true
    encrypt      = true
    # Supply bucket, key, region, and kms_key_id via `-backend-config=...`
  }
}

# Management/Organizations account provider (used strictly for member_account.tf & scp.tf).
provider "aws" {
  alias  = "org_management"
  region = var.aws_region

  default_tags {
    tags = {
      "ixde:ManagedBy" = "ixde-tofu"
      "ixde:Layer"     = "org-bootstrap"
    }
  }
}

# Dedicated IxDE member account provider assuming a scoped bootstrap role
# (NEVER full-Admin OrganizationAccountAccessRole!).
provider "aws" {
  region              = var.aws_region
  allowed_account_ids = var.ixde_member_account_id == null ? null : [var.ixde_member_account_id]

  dynamic "assume_role" {
    for_each = var.ixde_member_account_id == null ? [] : [var.ixde_member_account_id]
    content {
      role_arn     = "arn:aws:iam::${assume_role.value}:role/${var.ixde_bootstrap_role_name}"
      session_name = "ixde-tofu-bootstrap"
    }
  }

  default_tags {
    tags = {
      "ixde:ManagedBy" = "ixde-tofu"
      "ixde:Layer"     = "member-bootstrap"
    }
  }

  max_retries = 3
}

# Dedicated least-privilege provider for the wrapped RunsOn v3.6.0 deployment.
# Assumes `IxdeRunsOnDeployer` (defined in runs_on.tf), NEVER full-Admin
# OrganizationAccountAccessRole!
provider "aws" {
  alias               = "runs_on"
  region              = var.aws_region
  allowed_account_ids = var.runs_on_aws_account_id == null ? null : [var.runs_on_aws_account_id]

  dynamic "assume_role" {
    for_each = var.runs_on_aws_account_id == null ? [] : [var.runs_on_aws_account_id]
    content {
      role_arn     = "arn:aws:iam::${assume_role.value}:role/${var.runs_on_deployer_role_name}"
      session_name = "ixde-runs-on-deploy"
    }
  }

  default_tags {
    tags = {
      "ixde:ManagedBy" = "ixde-tofu"
      "ixde:Layer"     = "runs-on"
    }
  }

  max_retries = 3
}
