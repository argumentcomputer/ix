# Isolated VPC, AWS VPC Endpoints, KMS CMK, Account-Wide EBS Encryption + IMDSv2
# Defaults, and SSM Session Manager + Tailscale Access (ZERO public port 22!).

data "aws_availability_zones" "available" {
  state = "available"
}

# -----------------------------------------------------------------------------
# 1. Customer-Managed KMS CMK & Account-Wide Security Defaults
# -----------------------------------------------------------------------------

data "aws_iam_policy_document" "kms_key_policy" {
  statement {
    sid    = "EnableRootAccountAdministration"
    effect = "Allow"
    principals {
      type        = "AWS"
      identifiers = ["arn:aws:iam::${data.aws_caller_identity.member.account_id}:root"]
    }
    actions   = ["kms:*"]
    resources = ["*"]
  }

  statement {
    sid    = "AllowEbsS3DlmAndBudgetSnsServiceUse"
    effect = "Allow"
    principals {
      type        = "Service"
      identifiers = ["ec2.amazonaws.com", "s3.amazonaws.com", "dlm.amazonaws.com", "sns.amazonaws.com", "budgets.amazonaws.com"]
    }
    actions = [
      "kms:Decrypt",
      "kms:Encrypt",
      "kms:GenerateDataKey*",
      "kms:ReEncrypt*",
      "kms:CreateGrant",
      "kms:DescribeKey",
    ]
    resources = ["*"]

    condition {
      test     = "StringEquals"
      variable = "aws:SourceAccount"
      values   = [data.aws_caller_identity.member.account_id]
    }
  }
}

resource "aws_kms_key" "ixde" {
  description             = "IxDE 0.7 CMK for EBS volumes, Forgejo storage, and S3 IxStore v10 CAS"
  deletion_window_in_days = 30
  enable_key_rotation     = true
  policy                  = data.aws_iam_policy_document.kms_key_policy.json

  tags = {
    "ixde:ManagedBy" = "ixde-tofu"
    "ixde:Protected" = "true"
  }
}

resource "aws_kms_alias" "ixde" {
  name          = "alias/ixde-infra"
  target_key_id = aws_kms_key.ixde.key_id
}

# Enforce EBS KMS encryption by default across the entire member account region.
resource "aws_ebs_encryption_by_default" "enabled" {
  enabled = true
}

resource "aws_ebs_default_kms_key" "ixde" {
  key_arn = aws_kms_key.ixde.arn
}

# Enforce IMDSv2 required by default across the entire member account region.
resource "aws_ec2_instance_metadata_defaults" "imdsv2_required" {
  http_endpoint               = "enabled"
  http_tokens                 = "required"
  http_put_response_hop_limit = 1
  instance_metadata_tags      = "enabled"
}

# -----------------------------------------------------------------------------
# 2. Dedicated VPC, Private/Public Subnets & VPC Endpoints (SSM + S3 + KMS + STS)
# -----------------------------------------------------------------------------

resource "aws_vpc" "ixde" {
  cidr_block           = var.vpc_cidr
  enable_dns_hostnames = true
  enable_dns_support   = true

  tags = {
    Name             = "ixde-vpc"
    "ixde:Protected" = "true"
  }
}

resource "aws_internet_gateway" "ixde" {
  vpc_id = aws_vpc.ixde.id

  tags = {
    Name = "ixde-igw"
  }
}

resource "aws_subnet" "public" {
  count                   = length(var.public_subnet_cidrs)
  vpc_id                  = aws_vpc.ixde.id
  cidr_block              = var.public_subnet_cidrs[count.index]
  availability_zone       = data.aws_availability_zones.available.names[count.index]
  map_public_ip_on_launch = false

  tags = {
    Name = "ixde-public-${count.index}"
    Tier = "public-egress"
  }
}

resource "aws_subnet" "private" {
  count                   = length(var.private_subnet_cidrs)
  vpc_id                  = aws_vpc.ixde.id
  cidr_block              = var.private_subnet_cidrs[count.index]
  availability_zone       = data.aws_availability_zones.available.names[count.index]
  map_public_ip_on_launch = false

  tags = {
    Name = "ixde-private-${count.index}"
    Tier = "private-ssm-tailscale"
  }
}

resource "aws_eip" "nat" {
  domain = "vpc"

  tags = {
    Name = "ixde-nat-eip"
  }
}

resource "aws_nat_gateway" "ixde" {
  allocation_id = aws_eip.nat.id
  subnet_id     = aws_subnet.public[0].id

  tags = {
    Name = "ixde-nat"
  }

  depends_on = [aws_internet_gateway.ixde]
}

resource "aws_route_table" "public" {
  vpc_id = aws_vpc.ixde.id

  route {
    cidr_block = "0.0.0.0/0"
    gateway_id = aws_internet_gateway.ixde.id
  }

  tags = {
    Name = "ixde-public-rt"
  }
}

resource "aws_route_table_association" "public" {
  count          = length(aws_subnet.public)
  subnet_id      = aws_subnet.public[count.index].id
  route_table_id = aws_route_table.public.id
}

resource "aws_route_table" "private" {
  vpc_id = aws_vpc.ixde.id

  route {
    cidr_block     = "0.0.0.0/0"
    nat_gateway_id = aws_nat_gateway.ixde.id
  }

  tags = {
    Name = "ixde-private-rt"
  }
}

resource "aws_route_table_association" "private" {
  count          = length(aws_subnet.private)
  subnet_id      = aws_subnet.private[count.index].id
  route_table_id = aws_route_table.private.id
}

# Security group for VPC interface endpoints (HTTPS 443 from VPC CIDR only).
resource "aws_security_group" "vpc_endpoints" {
  name        = "ixde-vpc-endpoints"
  description = "Allow HTTPS 443 from IxDE VPC to SSM, KMS, and STS interface endpoints"
  vpc_id      = aws_vpc.ixde.id

  ingress {
    description = "VPC internal HTTPS to AWS interface endpoints"
    from_port   = 443
    to_port     = 443
    protocol    = "tcp"
    cidr_blocks = [var.vpc_cidr]
  }

  tags = {
    Name = "ixde-vpc-endpoints"
  }
}

# S3 Gateway Endpoint: zero data-transfer fees between private EC2/Forgejo and IxStore v10 CAS!
resource "aws_vpc_endpoint" "s3" {
  vpc_id            = aws_vpc.ixde.id
  service_name      = "com.amazonaws.${var.aws_region}.s3"
  vpc_endpoint_type = "Gateway"
  route_table_ids   = [aws_route_table.private.id, aws_route_table.public.id]

  tags = {
    Name = "ixde-vpce-s3"
  }
}

locals {
  interface_endpoint_services = toset([
    "ssm",
    "ssmmessages",
    "ec2messages",
    "kms",
    "sts",
  ])
}

resource "aws_vpc_endpoint" "interface" {
  for_each            = local.interface_endpoint_services
  vpc_id              = aws_vpc.ixde.id
  service_name        = "com.amazonaws.${var.aws_region}.${each.value}"
  vpc_endpoint_type   = "Interface"
  private_dns_enabled = true
  subnet_ids          = aws_subnet.private[*].id
  security_group_ids  = [aws_security_group.vpc_endpoints.id]

  tags = {
    Name = "ixde-vpce-${each.value}"
  }
}

# -----------------------------------------------------------------------------
# 3. Compute Security Group & SSM/Tailscale Instance Profile (ZERO Port 22!)
# -----------------------------------------------------------------------------

resource "aws_security_group" "ixde_compute" {
  name        = "ixde-compute-ssm-tailscale"
  description = "IxDE compute nodes: ZERO inbound port 22; SSM Session Manager + Tailscale WireGuard egress only"
  vpc_id      = aws_vpc.ixde.id

  # Intentionally ZERO ingress blocks! All access flows through AWS SSM Session
  # Manager (outbound 443 via VPC endpoint) or Tailscale WireGuard (outbound UDP 41641 / DERP 443).

  egress {
    description = "Outbound HTTPS for SSM, S3, Tailscale control/DERP, Nix/Lake mirrors"
    from_port   = 443
    to_port     = 443
    protocol    = "tcp"
    cidr_blocks = ["0.0.0.0/0"]
  }

  egress {
    description = "Outbound Tailscale WireGuard peer-to-peer UDP"
    from_port   = 41641
    to_port     = 41641
    protocol    = "udp"
    cidr_blocks = ["0.0.0.0/0"]
  }

  tags = {
    Name             = "ixde-compute-ssm-tailscale"
    "ixde:NoPort22"  = "true"
    "ixde:Protected" = "true"
  }
}

data "aws_iam_policy_document" "ec2_assume" {
  statement {
    effect  = "Allow"
    actions = ["sts:AssumeRole"]
    principals {
      type        = "Service"
      identifiers = ["ec2.amazonaws.com"]
    }
  }
}

resource "aws_iam_role" "ixde_compute_instance" {
  name               = "IxdeComputeInstanceRole"
  description        = "SSM Session Manager + scoped S3 IxStore v10 CAS + Tailscale SSM parameter read"
  assume_role_policy = data.aws_iam_policy_document.ec2_assume.json

  tags = {
    "ixde:Protected" = "true"
  }
}

resource "aws_iam_role_policy_attachment" "compute_ssm_core" {
  role       = aws_iam_role.ixde_compute_instance.name
  policy_arn = "arn:aws:iam::aws:policy/AmazonSSMManagedInstanceCore"
}

data "aws_iam_policy_document" "compute_instance_scoped" {
  statement {
    sid    = "S3IxStoreV10ReadWriteAndBinaryCache"
    effect = "Allow"
    actions = [
      "s3:GetObject",
      "s3:PutObject",
      "s3:HeadObject",
    ]
    resources = [
      "${aws_s3_bucket.ixstore_v10.arn}/v10/*",
      "${aws_s3_bucket.binary_cache.arn}/*",
    ]
  }

  statement {
    sid       = "KmsForS3AndEbs"
    effect    = "Allow"
    actions   = ["kms:Decrypt", "kms:Encrypt", "kms:GenerateDataKey"]
    resources = [aws_kms_key.ixde.arn]
  }

  statement {
    sid       = "ReadTailscaleAuthKeyParam"
    effect    = "Allow"
    actions   = ["ssm:GetParameter"]
    resources = ["arn:aws:ssm:${var.aws_region}:${data.aws_caller_identity.member.account_id}:parameter${var.tailscale_auth_key_ssm_param}"]
  }
}

resource "aws_iam_role_policy" "compute_instance_scoped" {
  name   = "IxdeComputeInstanceScopedPolicy"
  role   = aws_iam_role.ixde_compute_instance.id
  policy = data.aws_iam_policy_document.compute_instance_scoped.json
}

resource "aws_iam_instance_profile" "ixde_compute" {
  name = "IxdeComputeInstanceProfile"
  role = aws_iam_role.ixde_compute_instance.name
}

# Hardened IMDSv2 + KMS-encrypted EBS launch template default used by `IxDE.Infra.Aws`
# `ec2_create_fleet` sweeps (ZERO port 22, ZERO static SSH keys, ZERO GH_TOKEN forwarding!).
data "aws_ami" "ubuntu_amd64" {
  most_recent = true
  owners      = ["099720109477"] # Canonical

  filter {
    name   = "name"
    values = ["ubuntu/images/hvm-ssd-gp3/ubuntu-noble-24.04-amd64-server-*"]
  }

  filter {
    name   = "virtualization-type"
    values = ["hvm"]
  }
}

resource "aws_launch_template" "ixde_compute_default" {
  name                   = "ixde-compute-default"
  description            = "Hardened IMDSv2 + KMS-encrypted EBS + SSM/Tailscale launch template (no public SSH)"
  image_id               = data.aws_ami.ubuntu_amd64.id
  instance_type          = "r8i.4xlarge"
  update_default_version = true
  vpc_security_group_ids = [aws_security_group.ixde_compute.id]

  # Terminate on guest shutdown by default so forgotten stopped boxes do not burn EBS silently.
  instance_initiated_shutdown_behavior = "terminate"

  iam_instance_profile {
    arn = aws_iam_instance_profile.ixde_compute.arn
  }

  metadata_options {
    http_endpoint               = "enabled"
    http_tokens                 = "required"
    http_put_response_hop_limit = 1
    instance_metadata_tags      = "enabled"
  }

  block_device_mappings {
    device_name = "/dev/sda1"
    ebs {
      volume_size           = 200
      volume_type           = "gp3"
      encrypted             = true
      kms_key_id            = aws_kms_key.ixde.arn
      delete_on_termination = true
    }
  }

  user_data = base64encode(<<-EOT
    #!/usr/bin/env bash
    set -euo pipefail
    # Disable public sshd listener & strip any AcceptEnv forwarding (SSM + Tailscale only).
    systemctl disable --now ssh.service ssh.socket 2>/dev/null || true
    # Enroll Tailscale from SSM SecureString if provisioned.
    if command -v tailscale >/dev/null 2>&1 && command -v aws >/dev/null 2>&1; then
      TS_KEY="$(aws ssm get-parameter --with-decryption --name '${var.tailscale_auth_key_ssm_param}' --query 'Parameter.Value' --output text 2>/dev/null || true)"
      if [ -n "$TS_KEY" ]; then
        tailscale up --authkey="$TS_KEY" --ssh --accept-routes=false || true
      fi
    fi
  EOT
  )

  tags = {
    "ixde:ManagedBy" = "ixde-tofu"
    "ixde:Protected" = "true"
  }
}
