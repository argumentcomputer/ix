# Scoped Least-Privilege Wrapper for `runs-on` v3.6.0 (`runs-on/runs-on/aws//modules/flex`).
#
# Closes `terraform-server/runs-on.tf` & `provider.tf` security flaws:
# - Replaces full-Admin `OrganizationAccountAccessRole` with a dedicated
#   least-privilege `IxdeRunsOnDeployer` IAM role + permission boundary!
# - Uses remote encrypted S3 state with native `use_lockfile = true` (zero
#   local `terraform.tfstate` leaking plaintext RunsOn license keys!).
# - Enforces `ssh_allowed = false`, finite `runner_max_runtime = 720`, and
#   `ixde:ManagedBy = ixde-tofu` cost-allocation tags.

# -----------------------------------------------------------------------------
# 1. Least-Privilege `IxdeRunsOnDeployer` IAM Role + Permission Boundary
# -----------------------------------------------------------------------------

data "aws_iam_policy_document" "runs_on_deployer_boundary" {
  # Explicitly permit ONLY the AWS service namespaces required by RunsOn flex
  # (CloudFormation, ECS Fargate, API Gateway, Lambda, SQS, DynamoDB, EC2,
  # CloudWatch Logs, EventBridge, SNS, SSM, Budgets, and scoped IAM roles).
  statement {
    sid    = "AllowRunsOnServiceScope"
    effect = "Allow"
    actions = [
      "apigateway:*",
      "budgets:*",
      "cloudformation:*",
      "cloudwatch:*",
      "dynamodb:*",
      "ec2:*",
      "ecr:GetAuthorizationToken",
      "ecr:BatchGetImage",
      "ecr:GetDownloadUrlForLayer",
      "ecs:*",
      "events:*",
      "iam:AttachRolePolicy",
      "iam:CreatePolicy",
      "iam:CreateRole",
      "iam:CreateInstanceProfile",
      "iam:AddRoleToInstanceProfile",
      "iam:DeleteInstanceProfile",
      "iam:DeletePolicy",
      "iam:DeleteRole",
      "iam:DeleteRolePolicy",
      "iam:DetachRolePolicy",
      "iam:Get*",
      "iam:List*",
      "iam:PassRole",
      "iam:PutRolePolicy",
      "iam:RemoveRoleFromInstanceProfile",
      "iam:TagRole",
      "lambda:*",
      "logs:*",
      "s3:*",
      "sns:*",
      "sqs:*",
      "ssm:GetParameter*",
      "ssm:PutParameter",
      "ssm:DeleteParameter",
      "ssm:AddTagsToResource",
      "sts:GetCallerIdentity",
    ]
    resources = ["*"]
  }

  # Hard ceiling: RunsOn deployer can NEVER leave Organizations, tamper with
  # SCPs, delete KMS keys, or disable account EBS/S3 security defaults!
  statement {
    sid    = "DenyPrivilegeEscalationAndOrgTampering"
    effect = "Deny"
    actions = [
      "organizations:*",
      "account:*",
      "kms:ScheduleKeyDeletion",
      "kms:DisableKey",
      "ec2:DisableEbsEncryptionByDefault",
      "s3:PutAccountPublicAccessBlock",
      "iam:CreateUser",
      "iam:CreateAccessKey",
      "iam:DeleteRolePermissionsBoundary",
      "iam:PutRolePermissionsBoundary",
    ]
    resources = ["*"]
  }
}

resource "aws_iam_policy" "runs_on_deployer_boundary" {
  name        = "IxdeRunsOnDeployerBoundary"
  description = "Permission boundary confining IxdeRunsOnDeployer away from Org/IAM-admin escalation"
  policy      = data.aws_iam_policy_document.runs_on_deployer_boundary.json

  tags = {
    "ixde:Protected" = "true"
  }
}

data "aws_iam_policy_document" "runs_on_deployer_assume" {
  statement {
    sid     = "AllowScopedOperatorsToAssumeRunsOnDeployer"
    effect  = "Allow"
    actions = ["sts:AssumeRole"]

    principals {
      type = "AWS"
      identifiers = length(var.runs_on_deployer_trusted_arns) > 0 ? var.runs_on_deployer_trusted_arns : [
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

resource "aws_iam_role" "runs_on_deployer" {
  name                 = var.runs_on_deployer_role_name
  description          = "Least-privilege deployer role for RunsOn v3.6.0 (replaces full-Admin OrganizationAccountAccessRole)"
  assume_role_policy   = data.aws_iam_policy_document.runs_on_deployer_assume.json
  permissions_boundary = aws_iam_policy.runs_on_deployer_boundary.arn
  max_session_duration = 3600

  tags = {
    "ixde:ManagedBy" = "ixde-tofu"
    "ixde:Protected" = "true"
  }
}

resource "aws_iam_role_policy" "runs_on_deployer_scoped" {
  name   = "IxdeRunsOnDeployerScopedPolicy"
  role   = aws_iam_role.runs_on_deployer.id
  policy = data.aws_iam_policy_document.runs_on_deployer_boundary.json
}

# -----------------------------------------------------------------------------
# 2. Wrapped `runs-on/runs-on/aws//modules/flex` v3.6.0
# -----------------------------------------------------------------------------

module "runs_on_flex" {
  count = var.runs_on_enabled ? 1 : 0

  source  = "runs-on/runs-on/aws//modules/flex"
  version = "3.6.0"

  providers = {
    aws = aws.runs_on
  }

  stack_name = "ixde-runs-on"

  github_organization = var.runs_on_github_organization
  license_key         = var.runs_on_license_key
  email               = var.runs_on_email

  vpc_id            = aws_vpc.ixde.id
  public_subnet_ids = aws_subnet.public[*].id

  app_size             = var.runs_on_app_size
  app_budget_daily_usd = var.runs_on_app_budget_daily_usd

  # SSM Session Manager stays enabled; public SSH port 22 stays OFF!
  ssh_allowed = false

  # Hard finite runtime backstop (12 h max per CI runner).
  runner_max_runtime = 720

  tags = {
    Project          = "ixde-0.7"
    "ixde:ManagedBy" = "ixde-tofu"
    "ixde:Protected" = "true"
  }
}
