# Private Self-Hosted Forgejo (v10+, Native SHA-256 + `reftable` Git Repos)
# on an Encrypted Graviton `t4g.medium` Host Behind Tailscale / SSM.
#
# Invariants:
# - ZERO public IP and ZERO open port 22 (private subnet + SSM + Tailscale only).
# - IMDSv2 required + KMS-encrypted gp3 root and data volumes.
# - Daily automated EBS snapshots via AWS Data Lifecycle Manager (DLM).
# - Separate encrypted S3 cold-mirror bucket WITHOUT Object Lock (mutable Git
#   refs must NEVER be Object-Locked!).
# - Tagged `ixde:Protected = true` so the 10-min EventBridge reaper never touches it.

data "aws_ami" "ubuntu_arm64" {
  count       = var.forgejo_enabled ? 1 : 0
  most_recent = true
  owners      = ["099720109477"] # Canonical

  filter {
    name   = "name"
    values = ["ubuntu/images/hvm-ssd-gp3/ubuntu-noble-24.04-arm64-server-*"]
  }

  filter {
    name   = "virtualization-type"
    values = ["hvm"]
  }
}

# -----------------------------------------------------------------------------
# 1. Encrypted S3 Cold Mirror Bucket (NO Object Lock for mutable Git refs!)
# -----------------------------------------------------------------------------

resource "aws_s3_bucket" "forgejo_mirror" {
  count  = var.forgejo_enabled ? 1 : 0
  bucket = "${var.bucket_name_prefix}-forgejo-mirror-${data.aws_caller_identity.member.account_id}-${var.aws_region}"
  # Deliberately object_lock_enabled = false: mutable Git bundles/refs must never be Object-Locked!
  object_lock_enabled = false

  tags = {
    Name                  = "ixde-forgejo-s3-mirror"
    "ixde:DeletionPolicy" = "orphan"
    "ixde:Protected"      = "true"
  }
}

resource "aws_s3_bucket_public_access_block" "forgejo_mirror" {
  count                   = var.forgejo_enabled ? 1 : 0
  bucket                  = one(aws_s3_bucket.forgejo_mirror).id
  block_public_acls       = true
  block_public_policy     = true
  ignore_public_acls      = true
  restrict_public_buckets = true
}

resource "aws_s3_bucket_versioning" "forgejo_mirror" {
  count  = var.forgejo_enabled ? 1 : 0
  bucket = one(aws_s3_bucket.forgejo_mirror).id
  versioning_configuration {
    status = "Enabled"
  }
}

resource "aws_s3_bucket_server_side_encryption_configuration" "forgejo_mirror" {
  count  = var.forgejo_enabled ? 1 : 0
  bucket = one(aws_s3_bucket.forgejo_mirror).id

  rule {
    apply_server_side_encryption_by_default {
      sse_algorithm     = "aws:kms"
      kms_master_key_id = aws_kms_key.ixde.arn
    }
    bucket_key_enabled = true
  }
}

resource "aws_s3_bucket_lifecycle_configuration" "forgejo_mirror" {
  count  = var.forgejo_enabled ? 1 : 0
  bucket = one(aws_s3_bucket.forgejo_mirror).id

  rule {
    id     = "mirror-cleanup"
    status = "Enabled"

    filter {}

    noncurrent_version_expiration {
      noncurrent_days = 30
    }

    abort_incomplete_multipart_upload {
      days_after_initiation = 1
    }
  }

  depends_on = [aws_s3_bucket_versioning.forgejo_mirror]
}

data "aws_iam_policy_document" "forgejo_mirror_tls_only" {
  count = var.forgejo_enabled ? 1 : 0

  statement {
    sid    = "DenyInsecureTransport"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions = ["s3:*"]
    resources = [
      one(aws_s3_bucket.forgejo_mirror).arn,
      "${one(aws_s3_bucket.forgejo_mirror).arn}/*",
    ]
    condition {
      test     = "Bool"
      variable = "aws:SecureTransport"
      values   = ["false"]
    }
  }

  statement {
    sid    = "RequireKmsEncryptionOnForgejoMirrorPut"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions   = ["s3:PutObject"]
    resources = ["${one(aws_s3_bucket.forgejo_mirror).arn}/*"]
    condition {
      test     = "StringNotEqualsIfExists"
      variable = "s3:x-amz-server-side-encryption"
      values   = ["aws:kms"]
    }
  }

  statement {
    sid    = "DenyMissingKmsEncryptionOnForgejoMirrorPut"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions   = ["s3:PutObject"]
    resources = ["${one(aws_s3_bucket.forgejo_mirror).arn}/*"]
    condition {
      test     = "Null"
      variable = "s3:x-amz-server-side-encryption"
      values   = ["true"]
    }
  }
}

resource "aws_s3_bucket_policy" "forgejo_mirror" {
  count  = var.forgejo_enabled ? 1 : 0
  bucket = one(aws_s3_bucket.forgejo_mirror).id
  policy = one(data.aws_iam_policy_document.forgejo_mirror_tls_only).json
}

# -----------------------------------------------------------------------------
# 2. Forgejo IAM Role (SSM + Tailscale Param + Scoped S3 Mirror)
# -----------------------------------------------------------------------------

resource "aws_iam_role" "forgejo" {
  count              = var.forgejo_enabled ? 1 : 0
  name               = "IxdeForgejoInstanceRole"
  description        = "SSM Session Manager + S3 cold-mirror sync for private SHA-256/reftable Forgejo"
  assume_role_policy = data.aws_iam_policy_document.ec2_assume.json

  tags = {
    "ixde:Protected" = "true"
  }
}

resource "aws_iam_role_policy_attachment" "forgejo_ssm_core" {
  count      = var.forgejo_enabled ? 1 : 0
  role       = one(aws_iam_role.forgejo).name
  policy_arn = "arn:aws:iam::aws:policy/AmazonSSMManagedInstanceCore"
}

data "aws_iam_policy_document" "forgejo_scoped" {
  count = var.forgejo_enabled ? 1 : 0

  statement {
    sid    = "ForgejoMirrorBucketWrite"
    effect = "Allow"
    actions = [
      "s3:GetObject",
      "s3:PutObject",
      "s3:ListBucket",
      "s3:DeleteObject",
    ]
    resources = [
      one(aws_s3_bucket.forgejo_mirror).arn,
      "${one(aws_s3_bucket.forgejo_mirror).arn}/*",
    ]
  }

  statement {
    sid       = "KmsForForgejoMirror"
    effect    = "Allow"
    actions   = ["kms:Decrypt", "kms:Encrypt", "kms:GenerateDataKey"]
    resources = [aws_kms_key.ixde.arn]
  }

  statement {
    sid       = "ReadTailscaleAuthKey"
    effect    = "Allow"
    actions   = ["ssm:GetParameter"]
    resources = ["arn:aws:ssm:${var.aws_region}:${data.aws_caller_identity.member.account_id}:parameter${var.tailscale_auth_key_ssm_param}"]
  }
}

resource "aws_iam_role_policy" "forgejo_scoped" {
  count  = var.forgejo_enabled ? 1 : 0
  name   = "IxdeForgejoScopedPolicy"
  role   = one(aws_iam_role.forgejo).id
  policy = one(data.aws_iam_policy_document.forgejo_scoped).json
}

resource "aws_iam_instance_profile" "forgejo" {
  count = var.forgejo_enabled ? 1 : 0
  name  = "IxdeForgejoInstanceProfile"
  role  = one(aws_iam_role.forgejo).name
}

# -----------------------------------------------------------------------------
# 3. Encrypted Graviton `t4g.medium` Host + Persistent KMS EBS + Daily DLM Snapshot
# -----------------------------------------------------------------------------

resource "aws_instance" "forgejo" {
  count                       = var.forgejo_enabled ? 1 : 0
  ami                         = one(data.aws_ami.ubuntu_arm64).id
  instance_type               = "t4g.medium"
  subnet_id                   = aws_subnet.private[0].id
  associate_public_ip_address = false
  vpc_security_group_ids      = [aws_security_group.ixde_compute.id]
  iam_instance_profile        = one(aws_iam_instance_profile.forgejo).name
  ebs_optimized               = true

  metadata_options {
    http_endpoint               = "enabled"
    http_tokens                 = "required"
    http_put_response_hop_limit = 1
    instance_metadata_tags      = "enabled"
  }

  root_block_device {
    volume_size           = 30
    volume_type           = "gp3"
    encrypted             = true
    kms_key_id            = aws_kms_key.ixde.arn
    delete_on_termination = true
  }

  user_data = <<-EOT
    #!/usr/bin/env bash
    set -euo pipefail
    # Disable public SSH listener (Tailscale + SSM only; zero GH_TOKEN forwarding!).
    systemctl disable --now ssh.service ssh.socket 2>/dev/null || true

    # Wait for asynchronous aws_volume_attachment (/dev/sdf -> NVMe secondary volume)
    # before formatting and mounting persistent KMS-encrypted Forgejo data at /var/lib/forgejo.
    ROOT_PKNAME="$(lsblk -no PKNAME "$(findmnt -no SOURCE /)" 2>/dev/null | head -n1 || true)"
    DATA_DEV=""
    for _ in $(seq 1 60); do
      for cand in /dev/sdf /dev/xvdf /dev/nvme1n1; do
        if [ -b "$cand" ]; then
          REAL_DEV="$(readlink -f "$cand")"
          if [ -n "$ROOT_PKNAME" ] && [ "$(basename "$REAL_DEV")" = "$ROOT_PKNAME" ]; then
            continue
          fi
          DATA_DEV="$REAL_DEV"
          break 2
        fi
      done
      sleep 2
    done
    if [ -n "$DATA_DEV" ] && [ -b "$DATA_DEV" ]; then
      blkid "$DATA_DEV" || mkfs.ext4 -L forgejo-data "$DATA_DEV"
      mkdir -p /var/lib/forgejo
      grep -q "LABEL=forgejo-data" /etc/fstab || echo "LABEL=forgejo-data /var/lib/forgejo ext4 defaults,nofail 0 2" >> /etc/fstab
      mount -a
    fi

    # Write Forgejo baseline configuration defaulting all new repos to SHA-256 + reftable.
    mkdir -p /etc/forgejo
    cat >/etc/forgejo/app.ini <<'EOF'
    [server]
    DOMAIN           = ${var.forgejo_domain}
    HTTP_ADDR        = 127.0.0.1
    HTTP_PORT        = 3000
    ROOT_URL         = https://${var.forgejo_domain}/
    DISABLE_SSH      = false
    START_SSH_SERVER = true
    SSH_LISTEN_HOST  = 127.0.0.1
    SSH_LISTEN_PORT  = 2222

    [repository]
    ROOT                  = /var/lib/forgejo/repositories
    DEFAULT_OBJECT_FORMAT = sha256
    DEFAULT_REF_FORMAT    = reftable

    [security]
    INSTALL_LOCK = true
    EOF

    # Configure daily cold mirror script to S3 (encrypted, non-Object-Locked bucket).
    cat >/usr/local/sbin/ixde-forgejo-mirror.sh <<'EOF'
    #!/usr/bin/env bash
    set -euo pipefail
    if command -v aws >/dev/null 2>&1 && [ -d /var/lib/forgejo/repositories ]; then
      aws s3 sync /var/lib/forgejo/repositories "s3://${one(aws_s3_bucket.forgejo_mirror).id}/repositories/" --sse aws:kms --sse-kms-key-id "${aws_kms_key.ixde.arn}" --delete
    fi
    EOF
    chmod 0750 /usr/local/sbin/ixde-forgejo-mirror.sh
  EOT

  tags = {
    Name                  = "ixde-forgejo-graviton"
    "ixde:ManagedBy"      = "ixde-tofu"
    "ixde:Protected"      = "true"
    "ixde:DeletionPolicy" = "orphan"
    "ixde:GitFormat"      = "sha256-reftable"
  }
}

resource "aws_ebs_volume" "forgejo_data" {
  count             = var.forgejo_enabled ? 1 : 0
  availability_zone = one(aws_instance.forgejo).availability_zone
  size              = var.forgejo_data_volume_gib
  type              = "gp3"
  encrypted         = true
  kms_key_id        = aws_kms_key.ixde.arn

  lifecycle {
    prevent_destroy = true
  }

  tags = {
    Name                  = "ixde-forgejo-data"
    "ixde:SnapshotPolicy" = "forgejo-daily"
    "ixde:DeletionPolicy" = "orphan"
    "ixde:Protected"      = "true"
  }
}

resource "aws_volume_attachment" "forgejo_data" {
  count       = var.forgejo_enabled ? 1 : 0
  device_name = "/dev/sdf"
  volume_id   = one(aws_ebs_volume.forgejo_data).id
  instance_id = one(aws_instance.forgejo).id
}

# Daily automated EBS snapshot policy via AWS Data Lifecycle Manager (DLM).
data "aws_iam_policy_document" "dlm_assume" {
  count = var.forgejo_enabled ? 1 : 0

  statement {
    effect  = "Allow"
    actions = ["sts:AssumeRole"]
    principals {
      type        = "Service"
      identifiers = ["dlm.amazonaws.com"]
    }
  }
}

resource "aws_iam_role" "dlm_lifecycle" {
  count              = var.forgejo_enabled ? 1 : 0
  name               = "IxdeForgejoDlmSnapshotRole"
  assume_role_policy = one(data.aws_iam_policy_document.dlm_assume).json

  tags = {
    "ixde:Protected" = "true"
  }
}

resource "aws_iam_role_policy_attachment" "dlm_default" {
  count      = var.forgejo_enabled ? 1 : 0
  role       = one(aws_iam_role.dlm_lifecycle).name
  policy_arn = "arn:aws:iam::aws:policy/service-role/AWSDataLifecycleManagerServiceRole"
}

resource "aws_dlm_lifecycle_policy" "forgejo_daily_snapshot" {
  count              = var.forgejo_enabled ? 1 : 0
  description        = "Daily encrypted EBS snapshot of IxDE Forgejo SHA-256/reftable volume (14-day retention)"
  execution_role_arn = one(aws_iam_role.dlm_lifecycle).arn
  state              = "ENABLED"

  policy_details {
    resource_types = ["VOLUME"]

    schedule {
      name = "daily-forgejo-ebs-snapshots"

      create_rule {
        interval      = 24
        interval_unit = "HOURS"
        times         = ["04:00"]
      }

      retain_rule {
        count = 14
      }

      copy_tags = true
    }

    target_tags = {
      "ixde:SnapshotPolicy" = "forgejo-daily"
    }
  }

  tags = {
    "ixde:Protected" = "true"
  }
}
