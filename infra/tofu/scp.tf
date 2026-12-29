# AWS Organizations Service Control Policies (SCPs) for the Dedicated IxDE Member Account.
#
# IMPORTANT: AWS Organizations SCPs do NOT apply to the management (payer) account!
# These SCPs attach strictly to the dedicated IxDE member account created/referenced
# in `member_account.tf`, guaranteeing defense-in-depth enforcement even if IAM
# policies inside the member account are misconfigured.

# -----------------------------------------------------------------------------
# 1. Baseline Security & Cost Guardrail SCP (Always Attached to Member Account)
# -----------------------------------------------------------------------------

data "aws_iam_policy_document" "ixde_guardrail_scp" {
  # Block leaving the Organization, disabling account-level EBS/S3 protections,
  # or deleting KMS keys, S3 CAS buckets/policies, reaper Lambda/EventBridge, or Budgets!
  statement {
    sid    = "DenyTamperingWithOrgAndAccountDefaults"
    effect = "Deny"
    actions = [
      "organizations:LeaveOrganization",
      "ec2:DisableEbsEncryptionByDefault",
      "ec2:ModifyInstanceMetadataDefaults",
      "s3:PutAccountPublicAccessBlock",
      "kms:ScheduleKeyDeletion",
      "kms:DisableKey",
      "kms:DeleteAlias",
      "iam:DeleteRolePermissionsBoundary",
    ]
    resources = ["*"]
  }

  statement {
    sid    = "DenyDeletingIxdeCasBucketsAndPolicies"
    effect = "Deny"
    actions = [
      "s3:DeleteBucket",
      "s3:DeleteBucketPolicy",
      "s3:PutBucketPublicAccessBlock",
    ]
    resources = [
      "arn:aws:s3:::${var.bucket_name_prefix}-*",
    ]
  }

  statement {
    sid    = "DenyMutatingIxdeCasBucketAndKmsPoliciesExceptBootstrap"
    effect = "Deny"
    actions = [
      "s3:PutBucketPolicy",
      "kms:PutKeyPolicy",
    ]
    resources = [
      "arn:aws:s3:::${var.bucket_name_prefix}-*",
      "arn:aws:kms:*:*:key/*",
    ]

    condition {
      test     = "ArnNotLike"
      variable = "aws:PrincipalArn"
      values   = ["arn:aws:iam::*:role/${var.ixde_bootstrap_role_name}"]
    }
  }

  statement {
    sid    = "DenyDeletingReaperAndBudgets"
    effect = "Deny"
    actions = [
      "lambda:DeleteFunction",
      "events:DeleteRule",
      "events:RemoveTargets",
      "events:DisableRule",
      "budgets:DeleteBudget",
      "budgets:DeleteBudgetAction",
    ]
    resources = [
      "arn:aws:lambda:*:*:function:ixde-lease-reaper*",
      "arn:aws:events:*:*:rule/ixde-lease-reaper*",
      "arn:aws:budgets::*:budget/ixde-*",
    ]
  }

  statement {
    sid    = "DenyMutatingReaperAndBudgetsExceptBootstrap"
    effect = "Deny"
    actions = [
      "lambda:UpdateFunctionCode",
      "lambda:UpdateFunctionConfiguration",
      "lambda:PutFunctionConcurrency",
      "events:PutRule",
      "events:PutTargets",
      "budgets:UpdateBudget",
      "budgets:ModifyBudget",
      "budgets:UpdateBudgetAction",
    ]
    resources = [
      "arn:aws:lambda:*:*:function:ixde-lease-reaper*",
      "arn:aws:events:*:*:rule/ixde-lease-reaper*",
      "arn:aws:budgets::*:budget/ixde-*",
    ]

    condition {
      test     = "ArnNotLike"
      variable = "aws:PrincipalArn"
      values   = ["arn:aws:iam::*:role/${var.ixde_bootstrap_role_name}"]
    }
  }

  # Mirror Cedar `forbid-unencrypted-ebs`: deny launching EC2 or creating EBS without encryption.
  statement {
    sid       = "DenyUnencryptedEbs"
    effect    = "Deny"
    actions   = ["ec2:CreateVolume", "ec2:RunInstances"]
    resources = ["arn:aws:ec2:*:*:volume/*"]

    condition {
      test     = "BoolIfExists"
      variable = "ec2:Encrypted"
      values   = ["false"]
    }
  }

  # Mirror Cedar `forbid-missing-imdsv2`: require IMDSv2 session tokens on every launch
  # (`StringNotEqualsIfExists` + explicit `Null = true` Deny across RunInstances & CreateFleet!).
  statement {
    sid       = "DenyImdsV1Launch"
    effect    = "Deny"
    actions   = ["ec2:RunInstances", "ec2:CreateFleet"]
    resources = ["arn:aws:ec2:*:*:instance/*"]

    condition {
      test     = "StringNotEqualsIfExists"
      variable = "ec2:MetadataHttpTokens"
      values   = ["required"]
    }
  }

  statement {
    sid       = "DenyImdsV1LaunchMissingMetadataTokens"
    effect    = "Deny"
    actions   = ["ec2:RunInstances", "ec2:CreateFleet"]
    resources = ["arn:aws:ec2:*:*:instance/*"]

    condition {
      test     = "Null"
      variable = "ec2:MetadataHttpTokens"
      values   = ["true"]
    }
  }

  # Mirror Cedar `forbid-unapproved-region`: deny EC2/S3/KMS operations outside allowed_regions
  # (exempting global control-plane services IAM, STS, Organizations, Budgets, CostExplorer).
  statement {
    sid    = "DenyUnapprovedRegions"
    effect = "Deny"
    not_actions = [
      "budgets:*",
      "ce:*",
      "iam:*",
      "organizations:*",
      "sts:*",
      "support:*",
    ]
    resources = ["*"]

    condition {
      test     = "StringNotEqualsIfExists"
      variable = "aws:RequestedRegion"
      values   = var.allowed_regions
    }
  }

  # Mirror Cedar `forbid-unapproved-family`: deny launching EC2 outside the approved family list.
  # Paired `StringNotEqualsIfExists` + explicit `Null = true` Deny on `arn:aws:ec2:*:*:instance/*`
  # (where AWS always populates single-valued `ec2:InstanceType` for both `RunInstances` and
  # `CreateFleet`, closing P2-6 while leaving non-instance resources like volumes/ENIs unaffected;
  # note `DenyUnapprovedRegions` above intentionally uses `IfExists` alone for global services).
  statement {
    sid       = "DenyUnapprovedInstanceFamilies"
    effect    = "Deny"
    actions   = ["ec2:RunInstances", "ec2:CreateFleet"]
    resources = ["arn:aws:ec2:*:*:instance/*"]

    condition {
      test     = "StringNotEqualsIfExists"
      variable = "ec2:InstanceType"
      values   = var.allowed_instance_families
    }
  }

  statement {
    sid       = "DenyUnapprovedInstanceFamiliesMissingType"
    effect    = "Deny"
    actions   = ["ec2:RunInstances", "ec2:CreateFleet"]
    resources = ["arn:aws:ec2:*:*:instance/*"]

    condition {
      test     = "Null"
      variable = "ec2:InstanceType"
      values   = ["true"]
    }
  }
}

resource "aws_organizations_policy" "ixde_guardrail_scp" {
  count       = var.create_member_account || var.ixde_member_account_id != null ? 1 : 0
  provider    = aws.org_management
  name        = "IxdeMemberSecurityGuardrailScp"
  description = "Enforces encrypted EBS, IMDSv2, approved regions, and approved EC2 families in the IxDE member account."
  type        = "SERVICE_CONTROL_POLICY"
  content     = data.aws_iam_policy_document.ixde_guardrail_scp.json
}

resource "aws_organizations_policy_attachment" "ixde_guardrail_scp" {
  count     = local.effective_member_account_id != null ? 1 : 0
  provider  = aws.org_management
  policy_id = one(aws_organizations_policy.ixde_guardrail_scp).id
  target_id = local.effective_member_account_id
}

# -----------------------------------------------------------------------------
# 2. Budget-Action Emergency Hard-Cap SCP (`Deny ec2:RunInstances` ONLY)
#
# Mirrors `AgentM` reserved `Stop` lane at the AWS Organizations layer:
# Blocks ALL new compute creation (`RunInstances`, `CreateFleet`,
# `CreateCapacityReservation`) while intentionally leaving `StopInstances`,
# `TerminateInstances`, `CancelCapacityReservation`, `Describe*`, and `s3:PutObject`
# (Spot/emergency checkpoint drain) UNBLOCKED!
# -----------------------------------------------------------------------------

data "aws_iam_policy_document" "budget_emergency_deny_run_instances_scp" {
  statement {
    sid    = "DenyNewComputeWhenBudgetExhausted"
    effect = "Deny"
    actions = [
      "ec2:RunInstances",
      "ec2:CreateFleet",
      "ec2:CreateCapacityReservation",
    ]
    resources = ["*"]
  }
}

resource "aws_organizations_policy" "budget_emergency_scp" {
  count       = var.create_member_account || var.ixde_member_account_id != null ? 1 : 0
  provider    = aws.org_management
  name        = "IxdeBudgetEmergencyDenyRunInstances"
  description = "Hard account backstop denying ec2:RunInstances/CreateFleet when budget is exceeded (preserves Stop/Terminate lane)."
  type        = "SERVICE_CONTROL_POLICY"
  content     = data.aws_iam_policy_document.budget_emergency_deny_run_instances_scp.json
}

resource "aws_organizations_policy_attachment" "budget_emergency_scp" {
  count     = var.budget_emergency_scp_attached && local.effective_member_account_id != null ? 1 : 0
  provider  = aws.org_management
  policy_id = one(aws_organizations_policy.budget_emergency_scp).id
  target_id = local.effective_member_account_id
}
