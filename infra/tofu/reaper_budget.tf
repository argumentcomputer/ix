# Layer-2 & Layer-3 Cost Defense-in-Depth:
# 1. AWS Budget (80% forecasted/actual SNS alert + 100% hard IAM-deny Budget Action
#    attaching `Deny ec2:RunInstances / CreateFleet / CreateCapacityReservation` to
#    `IxdeActuatorRole`, while preserving `StopInstances` / `TerminateInstances`!).
# 2. 10-minute EventBridge scheduled Lambda reaper terminating/stopping expired
#    `ixde:ExpiresAt` or orphaned `ixde:ManagedBy=ixde` instances and expired
#    Capacity Reservations.

# -----------------------------------------------------------------------------
# 1. SNS Alert Topic + Hard IAM-Deny Policy for AWS Budget Action (80% / 100%)
# -----------------------------------------------------------------------------

resource "aws_sns_topic" "budget_alerts" {
  name              = "ixde-budget-alerts"
  kms_master_key_id = aws_kms_key.ixde.id

  tags = {
    "ixde:Protected" = "true"
  }
}

resource "aws_sns_topic_subscription" "budget_email" {
  for_each  = toset(var.budget_alert_emails)
  topic_arn = aws_sns_topic.budget_alerts.arn
  protocol  = "email"
  endpoint  = each.value
}

data "aws_iam_policy_document" "budget_deny_new_compute" {
  # Mirrors `AgentM` reserved `Stop` lane: denies ALL new launches at 100% budget
  # while keeping `StopInstances`, `TerminateInstances`, `CancelCapacityReservation`,
  # `Describe*`, and S3 checkpoint drain fully allowed!
  statement {
    sid    = "HardDenyNewComputeAt100PctBudget"
    effect = "Deny"
    actions = [
      "ec2:RunInstances",
      "ec2:CreateFleet",
      "ec2:CreateCapacityReservation",
    ]
    resources = ["*"]
  }
}

resource "aws_iam_policy" "budget_deny_run_instances" {
  name        = "IxdeBudgetActionDenyRunInstances"
  description = "Attached automatically by AWS Budget Action at 100% monthly spend to halt new launches while allowing Stop/Terminate"
  policy      = data.aws_iam_policy_document.budget_deny_new_compute.json

  tags = {
    "ixde:Protected" = "true"
  }
}

data "aws_iam_policy_document" "budgets_action_assume" {
  statement {
    effect  = "Allow"
    actions = ["sts:AssumeRole"]
    principals {
      type        = "Service"
      identifiers = ["budgets.amazonaws.com"]
    }
  }
}

resource "aws_iam_role" "budgets_action_executor" {
  name               = "IxdeBudgetsActionExecutorRole"
  description        = "Scoped execution role for AWS Budgets Action to attach/detach IxdeBudgetActionDenyRunInstances"
  assume_role_policy = data.aws_iam_policy_document.budgets_action_assume.json

  tags = {
    "ixde:Protected" = "true"
  }
}

data "aws_iam_policy_document" "budgets_action_permissions" {
  statement {
    sid    = "AttachOrDetachOnlyBudgetDenyPolicyOnActuatorAndRunsOnRoles"
    effect = "Allow"
    actions = [
      "iam:AttachRolePolicy",
      "iam:DetachRolePolicy",
    ]
    resources = [
      aws_iam_role.ixde_actuator.arn,
      aws_iam_role.runs_on_deployer.arn,
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/runs-on-*",
      "arn:aws:iam::${data.aws_caller_identity.member.account_id}:role/ixde-runs-on-*",
    ]

    condition {
      test     = "ArnEquals"
      variable = "iam:PolicyARN"
      values   = [aws_iam_policy.budget_deny_run_instances.arn]
    }
  }

  # Allow attaching/detaching ONLY the emergency Deny-RunInstances SCP at 100% spend
  # so dynamically-created `runs-on-*` / `ixde-runs-on-*` runtime roles are halted too!
  statement {
    sid    = "AttachOrDetachEmergencyBudgetScpOnly"
    effect = "Allow"
    actions = [
      "organizations:AttachPolicy",
      "organizations:DetachPolicy",
    ]
    resources = [
      "arn:aws:organizations::*:policy/*/service_control_policy/*",
      "arn:aws:organizations::*:account/*/*",
    ]
  }
}

resource "aws_iam_role_policy" "budgets_action_permissions" {
  name   = "IxdeBudgetsActionScopedPolicy"
  role   = aws_iam_role.budgets_action_executor.id
  policy = data.aws_iam_policy_document.budgets_action_permissions.json
}

resource "aws_budgets_budget" "ixde_monthly" {
  name         = "ixde-monthly-hard-cap"
  budget_type  = "COST"
  limit_amount = tostring(var.monthly_budget_limit_usd)
  limit_unit   = "USD"
  time_unit    = "MONTHLY"

  notification {
    comparison_operator        = "GREATER_THAN"
    threshold                  = 80
    threshold_type             = "PERCENTAGE"
    notification_type          = "ACTUAL"
    subscriber_sns_topic_arns  = [aws_sns_topic.budget_alerts.arn]
    subscriber_email_addresses = var.budget_alert_emails
  }

  notification {
    comparison_operator        = "GREATER_THAN"
    threshold                  = 80
    threshold_type             = "PERCENTAGE"
    notification_type          = "FORECASTED"
    subscriber_sns_topic_arns  = [aws_sns_topic.budget_alerts.arn]
    subscriber_email_addresses = var.budget_alert_emails
  }

  notification {
    comparison_operator        = "GREATER_THAN"
    threshold                  = 100
    threshold_type             = "PERCENTAGE"
    notification_type          = "ACTUAL"
    subscriber_sns_topic_arns  = [aws_sns_topic.budget_alerts.arn]
    subscriber_email_addresses = var.budget_alert_emails
  }
}

resource "aws_budgets_budget_action" "deny_run_instances_at_100pct" {
  budget_name        = aws_budgets_budget.ixde_monthly.name
  action_type        = "APPLY_IAM_POLICY"
  approval_model     = "AUTOMATIC"
  notification_type  = "ACTUAL"
  execution_role_arn = aws_iam_role.budgets_action_executor.arn

  action_threshold {
    action_threshold_type  = "PERCENTAGE"
    action_threshold_value = 100
  }

  definition {
    iam_action_definition {
      policy_arn = aws_iam_policy.budget_deny_run_instances.arn
      roles = concat(
        [
          aws_iam_role.ixde_actuator.name,
          aws_iam_role.runs_on_deployer.name,
        ],
        var.runs_on_runtime_role_names,
      )
    }
  }

  subscriber {
    address           = aws_sns_topic.budget_alerts.arn
    subscription_type = "SNS"
  }
}

# Automatic account-wide Emergency SCP Budget Action at 100% monthly spend:
# Covers ALL dynamically named `runs-on-*` / `ixde-runs-on-*` runtime Lambda/EC2 roles
# created by CloudFormation without needing pre-known random suffixes (while keeping
# StopInstances / TerminateInstances / S3 drain unblocked!).
resource "aws_budgets_budget_action" "apply_emergency_scp_at_100pct" {
  count              = local.effective_member_account_id != null ? 1 : 0
  budget_name        = aws_budgets_budget.ixde_monthly.name
  action_type        = "APPLY_SCP_POLICY"
  approval_model     = "AUTOMATIC"
  notification_type  = "ACTUAL"
  execution_role_arn = aws_iam_role.budgets_action_executor.arn

  action_threshold {
    action_threshold_type  = "PERCENTAGE"
    action_threshold_value = 100
  }

  definition {
    scp_action_definition {
      policy_id  = one(aws_organizations_policy.budget_emergency_scp).id
      target_ids = [local.effective_member_account_id]
    }
  }

  subscriber {
    address           = aws_sns_topic.budget_alerts.arn
    subscription_type = "SNS"
  }
}

# -----------------------------------------------------------------------------
# 2. 10-Minute EventBridge Scheduled Lambda Reaper (`ixde:ExpiresAt` & Orphans)
# -----------------------------------------------------------------------------

data "archive_file" "reaper_zip" {
  type        = "zip"
  source_file = "${path.module}/lambda/reaper.py"
  output_path = "${path.module}/lambda/reaper.zip"
}

data "aws_iam_policy_document" "lambda_assume" {
  statement {
    effect  = "Allow"
    actions = ["sts:AssumeRole"]
    principals {
      type        = "Service"
      identifiers = ["lambda.amazonaws.com"]
    }
  }
}

resource "aws_iam_role" "reaper_lambda" {
  name               = "IxdeLeaseReaperLambdaRole"
  description        = "Least-privilege execution role for the 10-minute IxDE orphan & lease TTL reaper"
  assume_role_policy = data.aws_iam_policy_document.lambda_assume.json

  tags = {
    "ixde:Protected" = "true"
  }
}

resource "aws_iam_role_policy_attachment" "reaper_basic_logs" {
  role       = aws_iam_role.reaper_lambda.name
  policy_arn = "arn:aws:iam::aws:policy/service-role/AWSLambdaBasicExecutionRole"
}

data "aws_iam_policy_document" "reaper_permissions" {
  statement {
    sid    = "ReaperDescribeCompute"
    effect = "Allow"
    actions = [
      "ec2:DescribeInstances",
      "ec2:DescribeCapacityReservations",
    ]
    resources = ["*"]
  }

  # Reaper can stop/terminate expired or orphaned non-protected instances and
  # cancel expired Capacity Reservations, but NEVER terminate `ixde:Protected=true`!
  statement {
    sid    = "ReaperTerminateNonProtectedInstances"
    effect = "Allow"
    actions = [
      "ec2:StopInstances",
      "ec2:TerminateInstances",
    ]
    resources = ["arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:instance/*"]

    condition {
      test     = "StringNotEqualsIfExists"
      variable = "aws:ResourceTag/ixde:Protected"
      values   = ["true"]
    }
  }

  statement {
    sid       = "ReaperCancelExpiredCapacityReservations"
    effect    = "Allow"
    actions   = ["ec2:CancelCapacityReservation"]
    resources = ["arn:aws:ec2:*:${data.aws_caller_identity.member.account_id}:capacity-reservation/*"]

    condition {
      test     = "StringEquals"
      variable = "aws:ResourceTag/ixde:ManagedBy"
      values   = ["ixde"]
    }

    condition {
      test     = "StringNotEqualsIfExists"
      variable = "aws:ResourceTag/ixde:Protected"
      values   = ["true"]
    }
  }

  # Explicit defense-in-depth Deny ensuring the reaper can NEVER touch `ixde:Protected=true`.
  statement {
    sid    = "ReaperHardDenyProtectedResources"
    effect = "Deny"
    actions = [
      "ec2:StopInstances",
      "ec2:TerminateInstances",
      "ec2:CancelCapacityReservation",
    ]
    resources = ["*"]

    condition {
      test     = "StringEquals"
      variable = "aws:ResourceTag/ixde:Protected"
      values   = ["true"]
    }
  }
}

resource "aws_iam_role_policy" "reaper_permissions" {
  name   = "IxdeLeaseReaperScopedPolicy"
  role   = aws_iam_role.reaper_lambda.id
  policy = data.aws_iam_policy_document.reaper_permissions.json
}

resource "aws_lambda_function" "ixde_reaper" {
  function_name    = "ixde-lease-reaper"
  description      = "Out-of-band 10-minute reaper terminating expired ixde:ExpiresAt or orphaned ixde:ManagedBy=ixde instances"
  role             = aws_iam_role.reaper_lambda.arn
  runtime          = "python3.12"
  handler          = "reaper.handler"
  filename         = data.archive_file.reaper_zip.output_path
  source_code_hash = data.archive_file.reaper_zip.output_base64sha256
  timeout          = 60
  memory_size      = 128

  environment {
    variables = {
      ORPHAN_GRACE_MINUTES = tostring(var.reaper_orphan_grace_minutes)
      TARGET_REGIONS       = join(",", var.allowed_regions)
    }
  }

  tags = {
    "ixde:ManagedBy" = "ixde-tofu"
    "ixde:Protected" = "true"
  }
}

resource "aws_cloudwatch_event_rule" "reaper_10min" {
  name                = "ixde-lease-reaper-10min"
  description         = "Invoke ixde-lease-reaper every 10 minutes to reap expired leases and orphaned boxes"
  schedule_expression = "rate(10 minutes)"

  tags = {
    "ixde:Protected" = "true"
  }
}

resource "aws_cloudwatch_event_target" "reaper_10min" {
  rule      = aws_cloudwatch_event_rule.reaper_10min.name
  target_id = "ixde-lease-reaper-lambda"
  arn       = aws_lambda_function.ixde_reaper.arn
}

resource "aws_lambda_permission" "allow_eventbridge_reaper" {
  statement_id  = "AllowExecutionFromEventBridge10Min"
  action        = "lambda:InvokeFunction"
  function_name = aws_lambda_function.ixde_reaper.function_name
  principal     = "events.amazonaws.com"
  source_arn    = aws_cloudwatch_event_rule.reaper_10min.arn
}
