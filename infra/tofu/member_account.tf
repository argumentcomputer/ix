# Dedicated AWS Organizations Member Account & Scoped `IxdeActuatorRole`.
#
# CRITICAL ARCHITECTURAL INVARIANT:
# AWS Organizations Service Control Policies (SCPs) NEVER apply to the
# management (payer) account! Running compute in the management account makes
# hard `Deny ec2:RunInstances` budget-action SCPs silently ineffective.
# Therefore all IxDE compute, storage, Forgejo, and RunsOn workloads MUST live
# inside a dedicated Organizations member account under the `ixde` OU.

data "aws_organizations_organization" "current" {
  count    = var.create_member_account ? 1 : 0
  provider = aws.org_management
}

resource "aws_organizations_organizational_unit" "ixde" {
  count     = var.create_member_account ? 1 : 0
  provider  = aws.org_management
  name      = "ixde-workloads"
  parent_id = one(data.aws_organizations_organization.current).roots[0].id
}

resource "aws_organizations_account" "ixde_compute" {
  count                      = var.create_member_account ? 1 : 0
  provider                   = aws.org_management
  name                       = var.ixde_member_account_name
  email                      = var.ixde_member_account_email
  parent_id                  = one(aws_organizations_organizational_unit.ixde).id
  iam_user_access_to_billing = "DENY"
  # Use a scoped bootstrap role instead of full-admin OrganizationAccountAccessRole.
  role_name = var.ixde_bootstrap_role_name

  lifecycle {
    prevent_destroy = true
  }

  tags = {
    "ixde:ManagedBy" = "ixde-tofu"
    "ixde:Role"      = "dedicated-compute-member-account"
  }
}

locals {
  effective_member_account_id = coalesce(
    var.ixde_member_account_id,
    try(one(aws_organizations_account.ixde_compute).id, null),
  )
}

# -----------------------------------------------------------------------------
# Least-Privilege IAM Role for `crates/ix-aws` Hot-Plane Actuator
# (Mirrors `IxDE.Infra.Spec.synthesizeMinimalIam`: zero wildcard `*` IAM admin!)
# -----------------------------------------------------------------------------

data "aws_caller_identity" "member" {}

data "aws_iam_policy_document" "actuator_assume" {
  statement {
    sid     = "AllowScopedOperatorsToAssumeActuator"
    effect  = "Allow"
    actions = ["sts:AssumeRole"]

    principals {
      type = "AWS"
      identifiers = length(var.actuator_trusted_principal_arns) > 0 ? var.actuator_trusted_principal_arns : [
        "arn:aws:iam::${data.aws_caller_identity.member.account_id}:root"
      ]
    }

    condition {
      test     = "Bool"
      variable = "aws:SecureTransport"
      values   = ["true"]
    }
  }
}

resource "aws_iam_role" "ixde_actuator" {
  name                 = "IxdeActuatorRole"
  description          = "Least-privilege role for crates/ix-aws hot-plane EC2/S3/CostExplorer operations"
  assume_role_policy   = data.aws_iam_policy_document.actuator_assume.json
  max_session_duration = 3600

  tags = {
    "ixde:ManagedBy" = "ixde-tofu"
    "ixde:Protected" = "true"
  }
}

data "aws_iam_policy_document" "actuator_permissions" {
  # 1. Read-only EC2 discovery & LeaseId crash-recovery lookups.
  statement {
    sid    = "Ec2DescribeForSweepAndRecovery"
    effect = "Allow"
    actions = [
      "ec2:DescribeSubnets",
      "ec2:DescribeInstanceTypeOfferings",
      "ec2:DescribeInstances",
      "ec2:DescribeLaunchTemplates",
      "ec2:DescribeLaunchTemplateVersions",
      "ec2:DescribeCapacityReservations",
    ]
    resources = ["*"]
  }

  # 2. EC2 CreateFleet & RunInstances gated by mandatory ixde:* tags!
  statement {
    sid    = "Ec2TaggedCreateFleet"
    effect = "Allow"
    actions = [
      "ec2:CreateFleet",
      "ec2:RunInstances",
      "ec2:CreateTags",
      "ec2:CreateCapacityReservation",
    ]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:fleet/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:volume/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:network-interface/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:subnet/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:security-group/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:launch-template/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:capacity-reservation/*",
      "arn:aws:ec2:*::image/*",
    ]

    condition {
      test     = "StringEquals"
      variable = "aws:RequestedRegion"
      values   = var.allowed_regions
    }
  }

  # Enforce mandatory ixde:* lease/cost tags on every launched EC2 instance.
  statement {
    sid     = "DenyUntaggedEc2InstanceLaunch"
    effect  = "Deny"
    actions = ["ec2:RunInstances", "ec2:CreateFleet"]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
    ]

    condition {
      test     = "StringNotEquals"
      variable = "aws:RequestTag/ixde:ManagedBy"
      values   = ["ixde"]
    }
  }

  # 3. Lifecycle actions scoped strictly to ixde-managed instances (never touches Forgejo!).
  statement {
    sid    = "Ec2LifecycleScopedToIxdeManaged"
    effect = "Allow"
    actions = [
      "ec2:StartInstances",
      "ec2:StopInstances",
      "ec2:TerminateInstances",
      "ec2:ModifyInstanceAttribute",
      "ec2:CancelCapacityReservation",
    ]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:capacity-reservation/*",
    ]

    condition {
      test     = "StringEquals"
      variable = "aws:ResourceTag/ixde:ManagedBy"
      values   = ["ixde"]
    }
  }

  # 4. PassRole strictly to the SSM/Tailscale compute instance role (no arbitrary PassRole!).
  statement {
    sid       = "PassOnlyComputeInstanceRole"
    effect    = "Allow"
    actions   = ["iam:PassRole"]
    resources = [aws_iam_role.ixde_compute_instance.arn]

    condition {
      test     = "StringEquals"
      variable = "iam:PassedToService"
      values   = ["ec2.amazonaws.com"]
    }
  }

  # 5. Scoped S3 IxStore v10 CAS conditional PutObject / GetObject (zero DynamoDB!).
  statement {
    sid    = "S3IxStoreV10CasReadWrite"
    effect = "Allow"
    actions = [
      "s3:GetObject",
      "s3:PutObject",
      "s3:HeadObject",
      "s3:PutObjectRetention",
    ]
    resources = [
      "${aws_s3_bucket.ixstore_v10.arn}/v10/*",
    ]
  }

  # 6. KMS encrypt/decrypt strictly on the dedicated IxDE CMK for EBS + S3 CAS.
  statement {
    sid    = "KmsIxdeCmkUse"
    effect = "Allow"
    actions = [
      "kms:Decrypt",
      "kms:Encrypt",
      "kms:GenerateDataKey",
      "kms:GenerateDataKeyWithoutPlaintext",
      "kms:CreateGrant",
      "kms:DescribeKey",
    ]
    resources = [aws_kms_key.ixde.arn]
  }

  # 7. Read-only Cost Explorer reconciliation for E9 22 InfraReceipt drift checks.
  statement {
    sid       = "CostExplorerReadOnly"
    effect    = "Allow"
    actions   = ["ce:GetCostAndUsage"]
    resources = ["*"]
  }
}

resource "aws_iam_role_policy" "ixde_actuator_inline" {
  name   = "IxdeActuatorMinimalPolicy"
  role   = aws_iam_role.ixde_actuator.id
  policy = data.aws_iam_policy_document.actuator_permissions.json
}
