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
  # Block leaving the Organization or disabling account-level EBS/S3 protections.
  statement {
    sid    = "DenyTamperingWithOrgAndAccountDefaults"
    effect = "Deny"
    actions = [
      "organizations:LeaveOrganization",
      "ec2:DisableEbsEncryptionByDefault",
      "s3:PutAccountPublicAccessBlock",
    ]
    resources = ["*"]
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

  # Mirror Cedar `forbid-missing-imdsv2`: require IMDSv2 session tokens on every launch.
  statement {
    sid       = "DenyImdsV1Launch"
    effect    = "Deny"
    actions   = ["ec2:RunInstances"]
    resources = ["arn:aws:ec2:*:*:instance/*"]

    condition {
      test     = "StringNotEquals"
      variable = "ec2:MetadataHttpTokens"
      values   = ["required"]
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
      test     = "StringNotEquals"
      variable = "aws:RequestedRegion"
      values   = var.allowed_regions
    }
  }

  # Mirror Cedar `forbid-unapproved-family`: deny launching EC2 outside the approved family list.
  statement {
    sid       = "DenyUnapprovedInstanceFamilies"
    effect    = "Deny"
    actions   = ["ec2:RunInstances"]
    resources = ["arn:aws:ec2:*:*:instance/*"]

    condition {
      test     = "StringNotEqualsIfExists"
      variable = "ec2:InstanceType"
      values   = var.allowed_instance_families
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
