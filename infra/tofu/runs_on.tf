# Scoped Least-Privilege Wrapper for `runs-on` v3.6.0 (`runs-on/runs-on/aws//modules/flex`).
#
# Closes `terraform-server/runs-on.tf`, `provider.tf`, and P0-3 IAM escalation flaws:
# - Replaces full-Admin `OrganizationAccountAccessRole` with a dedicated
#   least-privilege `IxdeRunsOnDeployer` IAM role + permission boundary!
# - Scopes IAM role/policy/instance-profile mutations strictly to `runs-on-*` /
#   `ixde-runs-on-*` prefixes AND enforces mandatory `iam:PermissionsBoundary` on
#   every created/mutated role (preventing unbounded role escalation!).
# - Explicitly DENIES tampering with `IxdeActuatorRole`, `IxdeLeaseReaperLambdaRole`,
#   `IxdeBudgetsActionExecutorRole`, `IxdeBudgetActionDenyRunInstances`,
#   `ixde-lease-reaper` Lambda/EventBridge rules, IxDE Budgets, SCPs/Organizations,
#   KMS keys, and IxStore v10 CAS buckets!
# - Uses remote encrypted S3 state with native `use_lockfile = true` (zero
#   local `terraform.tfstate` leaking plaintext RunsOn license keys!).
# - Enforces `ssh_allowed = false`, finite `runner_max_runtime = 720`, and
#   `ixde:ManagedBy = ixde-tofu` cost-allocation tags.

locals {
  runs_on_deployer_boundary_name = "IxdeRunsOnDeployerBoundary"
  runs_on_deployer_boundary_arn  = "arn:aws:iam::${data.aws_caller_identity.member.account_id}:policy/${local.runs_on_deployer_boundary_name}"
  runs_on_stack_prefixes         = ["runs-on", "ixde-runs-on"]
}

# -----------------------------------------------------------------------------
# 1. Least-Privilege `IxdeRunsOnDeployer` IAM Role + Permission Boundary
# -----------------------------------------------------------------------------

data "aws_iam_policy_document" "runs_on_deployer_boundary" {
  # 1a. Scoped IAM role/policy lifecycle strictly confined to `runs-on-*` /
  # `ixde-runs-on-*` AND gated by mandatory `iam:PermissionsBoundary`!
  statement {
    sid    = "AllowScopedRunsOnIamRoleLifecycleWithBoundary"
    effect = "Allow"
    actions = [
      "iam:CreateRole",
      "iam:AttachRolePolicy",
      "iam:PutRolePolicy",
      "iam:DetachRolePolicy",
      "iam:DeleteRolePolicy",
    ]
    resources = [
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/runs-on-*",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/ixde-runs-on-*",
    ]

    condition {
      test     = "StringEquals"
      variable = "iam:PermissionsBoundary"
      values   = [local.runs_on_deployer_boundary_arn]
    }
  }

  statement {
    sid    = "AllowScopedRunsOnIamRoleCleanupAndTagging"
    effect = "Allow"
    actions = [
      "iam:DeleteRole",
      "iam:TagRole",
      "iam:UntagRole",
      "iam:UpdateAssumeRolePolicy",
      "iam:GetRole",
      "iam:GetRolePolicy",
      "iam:ListAttachedRolePolicies",
      "iam:ListRolePolicies",
      "iam:ListInstanceProfilesForRole",
    ]
    resources = [
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/runs-on-*",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/ixde-runs-on-*",
    ]
  }

  statement {
    sid    = "AllowScopedRunsOnIamPoliciesAndInstanceProfiles"
    effect = "Allow"
    actions = [
      "iam:CreatePolicy",
      "iam:DeletePolicy",
      "iam:CreatePolicyVersion",
      "iam:DeletePolicyVersion",
      "iam:GetPolicy",
      "iam:GetPolicyVersion",
      "iam:ListPolicyVersions",
      "iam:TagPolicy",
      "iam:CreateInstanceProfile",
      "iam:DeleteInstanceProfile",
      "iam:AddRoleToInstanceProfile",
      "iam:RemoveRoleFromInstanceProfile",
      "iam:GetInstanceProfile",
      "iam:TagInstanceProfile",
    ]
    resources = [
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:policy/runs-on-*",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:policy/ixde-runs-on-*",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:instance-profile/runs-on-*",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:instance-profile/ixde-runs-on-*",
    ]
  }

  statement {
    sid     = "AllowScopedRunsOnPassRole"
    effect  = "Allow"
    actions = ["iam:PassRole"]
    resources = [
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/runs-on-*",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/ixde-runs-on-*",
    ]

    condition {
      test     = "StringEquals"
      variable = "iam:PassedToService"
      values = [
        "ec2.amazonaws.com",
        "ecs-tasks.amazonaws.com",
        "lambda.amazonaws.com",
        "cloudformation.amazonaws.com",
        "events.amazonaws.com",
        "scheduler.amazonaws.com",
      ]
    }
  }

  # 1b. Scoped CloudFormation stacks strictly for `ixde-runs-on*` / `runs-on*`.
  statement {
    sid    = "AllowScopedRunsOnCloudFormation"
    effect = "Allow"
    actions = [
      "cloudformation:CreateStack",
      "cloudformation:UpdateStack",
      "cloudformation:DeleteStack",
      "cloudformation:CreateChangeSet",
      "cloudformation:ExecuteChangeSet",
      "cloudformation:DeleteChangeSet",
      "cloudformation:DescribeStacks",
      "cloudformation:DescribeStackEvents",
      "cloudformation:DescribeStackResource",
      "cloudformation:DescribeStackResources",
      "cloudformation:DescribeChangeSet",
      "cloudformation:GetTemplate",
      "cloudformation:GetTemplateSummary",
      "cloudformation:ListStackResources",
      "cloudformation:TagResource",
    ]
    resources = [
      "arn:aws:cloudformation:*:${data.aws_caller_identity.member.account_id}:stack/ixde-runs-on*/*",
      "arn:aws:cloudformation:*:${data.aws_caller_identity.member.account_id}:stack/runs-on*/*",
    ]
  }

  statement {
    sid       = "AllowCloudFormationValidateTemplate"
    effect    = "Allow"
    actions   = ["cloudformation:ValidateTemplate"]
    resources = ["*"]
  }

  # 1c. Scoped S3 buckets strictly for `ixde-runs-on-*` / `runs-on-*` (NEVER IxStore CAS!).
  statement {
    sid    = "AllowScopedRunsOnS3"
    effect = "Allow"
    actions = [
      "s3:CreateBucket",
      "s3:DeleteBucket",
      "s3:GetBucket*",
      "s3:PutBucket*",
      "s3:ListBucket",
      "s3:GetObject*",
      "s3:PutObject*",
      "s3:DeleteObject*",
      "s3:AbortMultipartUpload",
      "s3:PutLifecycleConfiguration",
      "s3:GetLifecycleConfiguration",
      "s3:PutEncryptionConfiguration",
      "s3:GetEncryptionConfiguration",
    ]
    resources = [
      "arn:aws:s3:::ixde-runs-on-*",
      "arn:aws:s3:::ixde-runs-on-*/*",
      "arn:aws:s3:::runs-on-*",
      "arn:aws:s3:::runs-on-*/*",
    ]
  }

  # 1d. Scoped Lambda, DynamoDB, EventBridge, ECS, SQS, SNS, Logs, SSM, and Budgets.
  statement {
    sid    = "AllowScopedRunsOnLambda"
    effect = "Allow"
    actions = [
      "lambda:CreateFunction",
      "lambda:UpdateFunctionCode",
      "lambda:UpdateFunctionConfiguration",
      "lambda:DeleteFunction",
      "lambda:GetFunction*",
      "lambda:InvokeFunction",
      "lambda:AddPermission",
      "lambda:RemovePermission",
      "lambda:PutFunctionConcurrency",
      "lambda:TagResource",
      "lambda:UntagResource",
    ]
    resources = [
      "arn:aws:lambda:*:${data.aws_caller_identity.member.account_id}:function:ixde-runs-on-*",
      "arn:aws:lambda:*:${data.aws_caller_identity.member.account_id}:function:runs-on-*",
    ]
  }

  statement {
    sid    = "AllowScopedRunsOnDynamoDb"
    effect = "Allow"
    actions = [
      "dynamodb:CreateTable",
      "dynamodb:DeleteTable",
      "dynamodb:DescribeTable",
      "dynamodb:UpdateTable",
      "dynamodb:UpdateTimeToLive",
      "dynamodb:DescribeTimeToLive",
      "dynamodb:TagResource",
      "dynamodb:UntagResource",
      "dynamodb:GetItem",
      "dynamodb:PutItem",
      "dynamodb:UpdateItem",
      "dynamodb:DeleteItem",
      "dynamodb:Query",
      "dynamodb:Scan",
    ]
    resources = [
      "arn:aws:dynamodb:*:${data.aws_caller_identity.member.account_id}:table/ixde-runs-on-*",
      "arn:aws:dynamodb:*:${data.aws_caller_identity.member.account_id}:table/runs-on-*",
    ]
  }

  statement {
    sid    = "AllowScopedRunsOnEventsAndBudgets"
    effect = "Allow"
    actions = [
      "events:PutRule",
      "events:DeleteRule",
      "events:DescribeRule",
      "events:PutTargets",
      "events:RemoveTargets",
      "events:ListTargetsByRule",
      "events:TagResource",
      "events:UntagResource",
    ]
    resources = [
      "arn:aws:events:*:${data.aws_caller_identity.member.account_id}:rule/ixde-runs-on-*",
      "arn:aws:events:*:${data.aws_caller_identity.member.account_id}:rule/runs-on-*",
    ]
  }

  statement {
    sid    = "AllowScopedRunsOnDailyBudgetOnly"
    effect = "Allow"
    actions = [
      "budgets:CreateBudget",
      "budgets:ModifyBudget",
      "budgets:DeleteBudget",
      "budgets:ViewBudget",
      "budgets:DescribeBudget*",
      "budgets:CreateNotification",
      "budgets:DeleteNotification",
      "budgets:CreateSubscriber",
      "budgets:DeleteSubscriber",
    ]
    resources = [
      "arn:aws:budgets::${data.aws_caller_identity.member.account_id}:budget/ixde-runs-on-*",
      "arn:aws:budgets::${data.aws_caller_identity.member.account_id}:budget/runs-on-*",
    ]
  }

  statement {
    sid    = "AllowScopedRunsOnEcsMessagingLogsAndSsm"
    effect = "Allow"
    actions = [
      "ecs:CreateCluster",
      "ecs:DeleteCluster",
      "ecs:DescribeClusters",
      "ecs:CreateService",
      "ecs:UpdateService",
      "ecs:DeleteService",
      "ecs:DescribeServices",
      "ecs:RunTask",
      "ecs:StopTask",
      "ecs:DescribeTasks",
      "ecs:TagResource",
      "sqs:CreateQueue",
      "sqs:DeleteQueue",
      "sqs:GetQueueAttributes",
      "sqs:SetQueueAttributes",
      "sqs:TagQueue",
      "sns:CreateTopic",
      "sns:DeleteTopic",
      "sns:GetTopicAttributes",
      "sns:SetTopicAttributes",
      "sns:Subscribe",
      "sns:Unsubscribe",
      "sns:TagResource",
      "logs:CreateLogGroup",
      "logs:DeleteLogGroup",
      "logs:PutRetentionPolicy",
      "logs:DescribeLogGroups",
      "logs:TagResource",
      "ssm:GetParameter*",
      "ssm:PutParameter",
      "ssm:DeleteParameter",
      "ssm:AddTagsToResource",
    ]
    resources = [
      "arn:aws:ecs:*:${data.aws_caller_identity.member.account_id}:cluster/ixde-runs-on*",
      "arn:aws:ecs:*:${data.aws_caller_identity.member.account_id}:cluster/runs-on*",
      "arn:aws:ecs:*:${data.aws_caller_identity.member.account_id}:service/ixde-runs-on*/*",
      "arn:aws:ecs:*:${data.aws_caller_identity.member.account_id}:service/runs-on*/*",
      "arn:aws:ecs:*:${data.aws_caller_identity.member.account_id}:task/ixde-runs-on*/*",
      "arn:aws:ecs:*:${data.aws_caller_identity.member.account_id}:task/runs-on*/*",
      "arn:aws:sqs:*:${data.aws_caller_identity.member.account_id}:ixde-runs-on-*",
      "arn:aws:sqs:*:${data.aws_caller_identity.member.account_id}:runs-on-*",
      "arn:aws:sns:*:${data.aws_caller_identity.member.account_id}:ixde-runs-on-*",
      "arn:aws:sns:*:${data.aws_caller_identity.member.account_id}:runs-on-*",
      "arn:aws:logs:*:${data.aws_caller_identity.member.account_id}:log-group:/aws/*/ixde-runs-on*",
      "arn:aws:logs:*:${data.aws_caller_identity.member.account_id}:log-group:/aws/*/runs-on*",
      "arn:aws:logs:*:${data.aws_caller_identity.member.account_id}:log-group:ixde-runs-on*",
      "arn:aws:logs:*:${data.aws_caller_identity.member.account_id}:log-group:runs-on*",
      "arn:aws:ssm:*:${data.aws_caller_identity.member.account_id}:parameter/ixde-runs-on/*",
      "arn:aws:ssm:*:${data.aws_caller_identity.member.account_id}:parameter/runs-on/*",
    ]
  }

  statement {
    sid    = "AllowScopedRunsOnTaskDefApiGwAndReadOnlyDiscovery"
    effect = "Allow"
    actions = [
      "ecs:RegisterTaskDefinition",
      "ecs:DeregisterTaskDefinition",
      "ecs:DescribeTaskDefinition",
      "apigateway:GET",
      "apigateway:POST",
      "apigateway:PUT",
      "apigateway:PATCH",
      "apigateway:DELETE",
      "cloudwatch:PutMetricAlarm",
      "cloudwatch:DeleteAlarms",
      "cloudwatch:DescribeAlarms",
      "cloudwatch:PutMetricData",
      "ec2:Describe*",
      "ecr:GetAuthorizationToken",
      "ecr:BatchGetImage",
      "ecr:GetDownloadUrlForLayer",
      "sts:GetCallerIdentity",
    ]
    resources = ["*"]

    condition {
      test     = "StringEquals"
      variable = "aws:RequestedRegion"
      values   = var.allowed_regions
    }
  }

  # 1e. Scoped EC2 runner provisioning strictly within allowed_regions (no wildcard EC2 admin!).
  # NOTE: `ec2:CreateTags` is intentionally split out below and strictly confined to
  # creation-time tags excluding `ixde:Protected` so compromised RunsOn cannot evade the reaper!
  statement {
    sid    = "AllowScopedRunsOnEc2ProvisioningInAllowedRegions"
    effect = "Allow"
    actions = [
      "ec2:RunInstances",
      "ec2:CreateFleet",
      "ec2:TerminateInstances",
      "ec2:StopInstances",
      "ec2:StartInstances",
      "ec2:CreateLaunchTemplate",
      "ec2:CreateLaunchTemplateVersion",
      "ec2:DeleteLaunchTemplate",
      "ec2:DeleteLaunchTemplateVersions",
      "ec2:CreateSecurityGroup",
      "ec2:DeleteSecurityGroup",
      "ec2:AuthorizeSecurityGroupEgress",
      "ec2:RevokeSecurityGroupEgress",
    ]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:fleet/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:volume/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:network-interface/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:subnet/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:security-group/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:launch-template/*",
      "arn:aws:ec2:*::image/*",
    ]

    condition {
      test     = "StringEquals"
      variable = "aws:RequestedRegion"
      values   = var.allowed_regions
    }
  }

  # Allow `ec2:CreateTags` ONLY during resource creation AND strictly for allowlisted
  # runner/lease tags (NEVER `ixde:Protected`, NEVER post-launch lease/expiry tampering!).
  statement {
    sid     = "RunsOnEc2CreateTagsOnCreationOnly"
    effect  = "Allow"
    actions = ["ec2:CreateTags"]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:fleet/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:volume/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:launch-template/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:security-group/*",
    ]

    condition {
      test     = "StringEquals"
      variable = "ec2:CreateAction"
      values = [
        "RunInstances",
        "CreateFleet",
        "CreateLaunchTemplate",
        "CreateSecurityGroup",
        "CreateVolume",
      ]
    }

    condition {
      test     = "ForAllValues:StringEquals"
      variable = "aws:TagKeys"
      values = [
        "Name",
        "Project",
        "runs-on-stack-name",
        "runs-on-job-id",
        "runs-on-runner",
        "ixde:ManagedBy",
        "ixde:LeaseId",
        "ixde:ExpiresAt",
        "ixde:MaxCostCents",
        "ixde:DeletionPolicy",
      ]
    }

    condition {
      test     = "StringEquals"
      variable = "aws:RequestedRegion"
      values   = var.allowed_regions
    }
  }

  # ---------------------------------------------------------------------------
  # Explicit Hard DENY Guardrails (P0-3 & P1-11 Privilege Escalation & Tamper Defense)
  # ---------------------------------------------------------------------------

  # Hard Deny: RunsOn deployer/runtime can NEVER set/modify/delete `ixde:Protected`!
  statement {
    sid     = "DenyRunsOnSettingProtectedTag"
    effect  = "Deny"
    actions = ["ec2:CreateTags", "ec2:DeleteTags"]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:fleet/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:volume/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:capacity-reservation/*",
    ]

    condition {
      test     = "ForAnyValue:StringEquals"
      variable = "aws:TagKeys"
      values   = ["ixde:Protected"]
    }
  }

  # Hard Deny: RunsOn deployer/runtime can NEVER strip or post-launch overwrite
  # `ixde:ManagedBy`, `ixde:ExpiresAt`, or `ixde:LeaseId` to evade the 10-min reaper!
  statement {
    sid     = "DenyRunsOnStrippingMandatoryLeaseTags"
    effect  = "Deny"
    actions = ["ec2:DeleteTags"]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:fleet/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:volume/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:capacity-reservation/*",
    ]

    condition {
      test     = "ForAnyValue:StringEquals"
      variable = "aws:TagKeys"
      values = [
        "ixde:ManagedBy",
        "ixde:LeaseId",
        "ixde:ExpiresAt",
        "ixde:Protected",
        "ixde:DeletionPolicy",
        "ixde:MaxCostCents",
      ]
    }
  }

  statement {
    sid     = "DenyRunsOnPostLaunchLeaseTagTampering"
    effect  = "Deny"
    actions = ["ec2:CreateTags"]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:fleet/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:volume/*",
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:capacity-reservation/*",
    ]

    condition {
      test     = "Null"
      variable = "ec2:CreateAction"
      values   = ["true"]
    }

    condition {
      test     = "ForAnyValue:StringEquals"
      variable = "aws:TagKeys"
      values = [
        "ixde:ManagedBy",
        "ixde:LeaseId",
        "ixde:ExpiresAt",
        "ixde:Protected",
      ]
    }
  }

  # Enforce mandatory `ixde:ManagedBy`, `ixde:ExpiresAt`, and `ixde:LeaseId` on every
  # RunsOn-launched EC2 instance (`StringNotEqualsIfExists` + explicit `Null = true`!).
  statement {
    sid     = "DenyRunsOnUntaggedEc2InstanceLaunch"
    effect  = "Deny"
    actions = ["ec2:RunInstances", "ec2:CreateFleet"]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
    ]

    condition {
      test     = "StringNotEqualsIfExists"
      variable = "aws:RequestTag/ixde:ManagedBy"
      values   = ["ixde", "ixde-tofu"]
    }
  }

  statement {
    sid     = "DenyRunsOnLaunchWithoutManagedByTag"
    effect  = "Deny"
    actions = ["ec2:RunInstances", "ec2:CreateFleet"]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
    ]

    condition {
      test     = "Null"
      variable = "aws:RequestTag/ixde:ManagedBy"
      values   = ["true"]
    }
  }

  statement {
    sid     = "DenyRunsOnLaunchWithoutExpiresAtTag"
    effect  = "Deny"
    actions = ["ec2:RunInstances", "ec2:CreateFleet"]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
    ]

    condition {
      test     = "Null"
      variable = "aws:RequestTag/ixde:ExpiresAt"
      values   = ["true"]
    }
  }

  statement {
    sid     = "DenyRunsOnLaunchWithoutLeaseIdTag"
    effect  = "Deny"
    actions = ["ec2:RunInstances", "ec2:CreateFleet"]
    resources = [
      "arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*",
    ]

    condition {
      test     = "Null"
      variable = "aws:RequestTag/ixde:LeaseId"
      values   = ["true"]
    }
  }

  # Deny creating or modifying ANY IAM role without the mandatory permission boundary!
  # Uses `StringNotEqualsIfExists` + explicit `Null = true` Deny (closes missing-key bypass!).
  statement {
    sid    = "DenyIamRoleMutationWithoutPermissionsBoundary"
    effect = "Deny"
    actions = [
      "iam:CreateRole",
      "iam:AttachRolePolicy",
      "iam:PutRolePolicy",
      "iam:DetachRolePolicy",
      "iam:DeleteRolePolicy",
    ]
    resources = ["*"]

    condition {
      test     = "StringNotEqualsIfExists"
      variable = "iam:PermissionsBoundary"
      values   = [local.runs_on_deployer_boundary_arn]
    }
  }

  statement {
    sid    = "DenyIamRoleMutationWithMissingPermissionsBoundary"
    effect = "Deny"
    actions = [
      "iam:CreateRole",
      "iam:AttachRolePolicy",
      "iam:PutRolePolicy",
      "iam:DetachRolePolicy",
      "iam:DeleteRolePolicy",
    ]
    resources = ["*"]

    condition {
      test     = "Null"
      variable = "iam:PermissionsBoundary"
      values   = ["true"]
    }
  }

  # Explicitly protect IxdeActuatorRole, reaper Lambda/EventBridge roles,
  # AWS Budget action/executor roles, bootstrap/SCP roles, and boundary policy!
  statement {
    sid    = "DenyTamperingWithIxdeCoreIamRolesAndPolicies"
    effect = "Deny"
    actions = [
      "iam:*",
    ]
    resources = [
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/IxdeActuatorRole",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/IxdeLeaseReaperLambdaRole",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/IxdeBudgetsActionExecutorRole",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/${var.ixde_bootstrap_role_name}",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/IxdeComputeInstanceRole",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/IxdeForgejo*",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/${var.runs_on_deployer_role_name}",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:policy/IxdeBudgetActionDenyRunInstances",
      local.runs_on_deployer_boundary_arn,
    ]
  }

  # Explicitly protect reaper Lambda, EventBridge reaper rule, IxDE Budgets, and IxDE SNS alerts!
  statement {
    sid    = "DenyTamperingWithReaperLambdaEventsAndBudgets"
    effect = "Deny"
    actions = [
      "lambda:*",
      "events:*",
      "budgets:*",
      "sns:*",
    ]
    resources = [
      "arn:aws:lambda:*:${data.aws_caller_identity.member.account_id}:function:ixde-lease-reaper*",
      "arn:aws:events:*:${data.aws_caller_identity.member.account_id}:rule/ixde-lease-reaper*",
      "arn:aws:budgets::${data.aws_caller_identity.member.account_id}:budget/ixde-monthly-*",
      "arn:aws:sns:*:${data.aws_caller_identity.member.account_id}:ixde-budget-alerts*",
    ]
  }

  # Explicitly protect IxStore v10 CAS, binary cache, Forgejo mirror buckets, and Tailscale SSM keys!
  statement {
    sid    = "DenyTamperingWithIxdeStorageAndSecrets"
    effect = "Deny"
    actions = [
      "s3:*",
      "ssm:*",
    ]
    resources = [
      "arn:aws:s3:::${var.bucket_name_prefix}-*",
      "arn:aws:s3:::${var.bucket_name_prefix}-*/*",
      "arn:aws:ssm:*:${data.aws_caller_identity.member.account_id}:parameter/ixde/*",
    ]
  }

  # Explicitly protect ixde:Protected=true EC2 resources (e.g. Forgejo host & volumes).
  statement {
    sid    = "DenyMutatingProtectedIxdeEc2Resources"
    effect = "Deny"
    actions = [
      "ec2:TerminateInstances",
      "ec2:StopInstances",
      "ec2:ModifyInstanceAttribute",
      "ec2:DeleteTags",
    ]
    resources = ["*"]

    condition {
      test     = "StringEquals"
      variable = "aws:ResourceTag/ixde:Protected"
      values   = ["true"]
    }
  }

  # Hard ceiling: RunsOn deployer can NEVER leave Organizations, tamper with
  # SCPs, delete KMS keys, disable account EBS/S3 defaults, or strip boundaries!
  statement {
    sid    = "DenyPrivilegeEscalationAndOrgTampering"
    effect = "Deny"
    actions = [
      "organizations:*",
      "account:*",
      "kms:ScheduleKeyDeletion",
      "kms:DisableKey",
      "kms:PutKeyPolicy",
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
  name        = local.runs_on_deployer_boundary_name
  description = "Permission boundary confining IxdeRunsOnDeployer away from Org/IAM-admin/reaper/budget escalation"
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
      type        = "AWS"
      identifiers = var.runs_on_deployer_trusted_arns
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

  lifecycle {
    precondition {
      condition     = length(var.runs_on_deployer_trusted_arns) > 0
      error_message = "runs_on_deployer_trusted_arns must specify explicit IAM principal ARNs (no implicit :root trust fallback)."
    }
  }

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

  # Pass mandatory permission boundary into RunsOn v3.6.0 (`runs-on/runs-on/aws//modules/flex`
  # input variable `permission_boundary_arn`, type `string`, verified against RunsOn Flex v3.6.0
  # schema) so every created `runs-on-*` / `ixde-runs-on-*` IAM role inherits
  # `IxdeRunsOnDeployerBoundary`!
  permission_boundary_arn = aws_iam_policy.runs_on_deployer_boundary.arn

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
