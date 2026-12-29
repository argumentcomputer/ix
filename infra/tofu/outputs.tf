output "ixde_member_account_id" {
  description = "Dedicated AWS Organizations member account ID where SCPs apply."
  value       = local.effective_member_account_id
}

output "ixde_actuator_role_arn" {
  description = "Least-privilege IAM role ARN for IxDE.Infra.Aws hot-plane operations."
  value       = aws_iam_role.ixde_actuator.arn
}

output "ixde_kms_key_arn" {
  description = "Customer-managed KMS CMK ARN used for EBS encryption and S3 IxStore v10 CAS."
  value       = aws_kms_key.ixde.arn
}

output "ixde_vpc_id" {
  description = "Dedicated IxDE VPC ID with SSM/S3/KMS/STS VPC endpoints and zero public port 22."
  value       = aws_vpc.ixde.id
}

output "ixde_compute_launch_template_id" {
  description = "Hardened IMDSv2 + KMS-encrypted EBS + SSM/Tailscale default launch template ID."
  value       = aws_launch_template.ixde_compute_default.id
}

output "ixstore_v10_cas_bucket" {
  description = "S3 IxStore v10 64-byte B2M16 CAS bucket name (If-None-Match:* conditional writes, zero DynamoDB)."
  value       = aws_s3_bucket.ixstore_v10.id
}

output "binary_cache_bucket" {
  description = "S3 Nix/Lake binary cache bucket name."
  value       = aws_s3_bucket.binary_cache.id
}

output "forgejo_instance_id" {
  description = "Private encrypted Graviton t4g.medium Forgejo (SHA-256 + reftable) instance ID."
  value       = try(one(aws_instance.forgejo).id, null)
}

output "forgejo_mirror_bucket" {
  description = "Encrypted S3 cold-mirror bucket for Forgejo repositories (non-Object-Locked)."
  value       = try(one(aws_s3_bucket.forgejo_mirror).id, null)
}

output "reaper_lambda_arn" {
  description = "ARN of the 10-minute EventBridge scheduled lease & orphan reaper Lambda."
  value       = aws_lambda_function.ixde_reaper.arn
}

output "runs_on_deployer_role_arn" {
  description = "Least-privilege IxdeRunsOnDeployer IAM role ARN replacing OrganizationAccountAccessRole."
  value       = aws_iam_role.runs_on_deployer.arn
}

output "runs_on_ingress_url" {
  description = "RunsOn GitHub App setup and webhook URL (when runs_on_enabled = true)."
  value       = try(one(module.runs_on_flex).ingress.url, null)
}
