# S3 `IxStore v10` (`64 B` `B2M16`) Content-Addressed Storage & Nix/Lake Binary Cache.
#
# Key invariants (IxDE 0.7 §7.3 & Cedar `forbid-mutable-git-object-lock`):
# - Native S3 conditional writes (`If-None-Match: *` / `If-Match`) — ZERO DynamoDB!
# - Block Public Access (all 4 booleans = true) + TLS-only + SSE-KMS (`aws_kms_key.ixde`).
# - Object Lock enabled at bucket level strictly for per-object retention on immutable
#   `v10/epochs/` checkpoints (+ 90-day Glacier Instant Retrieval transition).
# - NEVER apply Object Lock to mutable Git refs (bucket policy explicitly denies
#   Object Lock headers outside `v10/epochs/`!).
# - 21-day TTL expiration on `v10/cache/` + 1-day incomplete multipart upload abort.

# -----------------------------------------------------------------------------
# 1. `IxStore v10` `64 B` `B2M16` CAS Bucket
# -----------------------------------------------------------------------------

resource "aws_s3_bucket" "ixstore_v10" {
  bucket              = "${var.bucket_name_prefix}-cas-${data.aws_caller_identity.member.account_id}-${var.aws_region}"
  object_lock_enabled = true

  lifecycle {
    prevent_destroy = true
  }

  tags = {
    Name                  = "ixde-ixstore-v10-cas"
    "ixde:DeletionPolicy" = "orphan"
    "ixde:Protected"      = "true"
  }
}

resource "aws_s3_bucket_public_access_block" "ixstore_v10" {
  bucket                  = aws_s3_bucket.ixstore_v10.id
  block_public_acls       = true
  block_public_policy     = true
  ignore_public_acls      = true
  restrict_public_buckets = true
}

resource "aws_s3_bucket_versioning" "ixstore_v10" {
  bucket = aws_s3_bucket.ixstore_v10.id
  versioning_configuration {
    status = "Enabled"
  }
}

resource "aws_s3_bucket_server_side_encryption_configuration" "ixstore_v10" {
  bucket = aws_s3_bucket.ixstore_v10.id

  rule {
    apply_server_side_encryption_by_default {
      sse_algorithm     = "aws:kms"
      kms_master_key_id = aws_kms_key.ixde.arn
    }
    bucket_key_enabled = true
  }
}

resource "aws_s3_bucket_lifecycle_configuration" "ixstore_v10" {
  bucket = aws_s3_bucket.ixstore_v10.id

  # 1. Immutable epoch checkpoints: transition to Glacier Instant Retrieval after 90 days.
  rule {
    id     = "v10-epochs-glacier-ir-90d"
    status = "Enabled"

    filter {
      prefix = "v10/epochs/"
    }

    transition {
      days          = var.cas_object_lock_retention_days
      storage_class = "GLACIER_IR"
    }
  }

  # 2. Disposable elaboration / IxCC incremental caches: expire after 21 days.
  rule {
    id     = "v10-cache-ttl-21d"
    status = "Enabled"

    filter {
      prefix = "v10/cache/"
    }

    expiration {
      days = var.cas_cache_ttl_days
    }

    noncurrent_version_expiration {
      noncurrent_days = 7
    }
  }

  # 3. Abort orphaned multipart uploads within 1 day across the entire bucket.
  rule {
    id     = "abort-multipart-1d"
    status = "Enabled"

    filter {}

    abort_incomplete_multipart_upload {
      days_after_initiation = 1
    }
  }

  depends_on = [aws_s3_bucket_versioning.ixstore_v10]
}

data "aws_iam_policy_document" "ixstore_v10_policy" {
  statement {
    sid    = "DenyInsecureTransport"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions = ["s3:*"]
    resources = [
      aws_s3_bucket.ixstore_v10.arn,
      "${aws_s3_bucket.ixstore_v10.arn}/*",
    ]
    condition {
      test     = "Bool"
      variable = "aws:SecureTransport"
      values   = ["false"]
    }
  }

  statement {
    sid    = "RequireKmsEncryptionOnPut"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions   = ["s3:PutObject"]
    resources = ["${aws_s3_bucket.ixstore_v10.arn}/*"]
    condition {
      test     = "StringNotEqualsIfExists"
      variable = "s3:x-amz-server-side-encryption"
      values   = ["aws:kms"]
    }
  }

  statement {
    sid    = "DenyMissingKmsEncryptionOnPut"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions   = ["s3:PutObject"]
    resources = ["${aws_s3_bucket.ixstore_v10.arn}/*"]
    condition {
      test     = "Null"
      variable = "s3:x-amz-server-side-encryption"
      values   = ["true"]
    }
  }

  # Enforce Cedar `forbid-mutable-git-object-lock`: Object Lock retention/legal-hold
  # may ONLY be placed on immutable `v10/epochs/` objects — NEVER on mutable Git refs or caches!
  statement {
    sid    = "DenyObjectLockOutsideImmutableEpochs"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions = [
      "s3:PutObjectRetention",
      "s3:PutObjectLegalHold",
    ]
    not_resources = ["${aws_s3_bucket.ixstore_v10.arn}/v10/epochs/*"]
  }

  # Block `s3:PutObject` carrying `x-amz-object-lock-*` request headers outside `v10/epochs/*`
  # (separate statements so ANY Object-Lock header triggers Deny — keeping mutable Git refs unlocked!).
  statement {
    sid    = "DenyPutObjectLockModeOutsideEpochs"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions       = ["s3:PutObject"]
    not_resources = ["${aws_s3_bucket.ixstore_v10.arn}/v10/epochs/*"]
    condition {
      test     = "Null"
      variable = "s3:object-lock-mode"
      values   = ["false"]
    }
  }

  statement {
    sid    = "DenyPutObjectLockRetainUntilOutsideEpochs"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions       = ["s3:PutObject"]
    not_resources = ["${aws_s3_bucket.ixstore_v10.arn}/v10/epochs/*"]
    condition {
      test     = "Null"
      variable = "s3:object-lock-retain-until-date"
      values   = ["false"]
    }
  }

  statement {
    sid    = "DenyPutObjectLockLegalHoldOutsideEpochs"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions       = ["s3:PutObject"]
    not_resources = ["${aws_s3_bucket.ixstore_v10.arn}/v10/epochs/*"]
    condition {
      test     = "Null"
      variable = "s3:object-lock-legal-hold"
      values   = ["false"]
    }
  }

  # Require Object-Lock `x-amz-object-lock-mode` and `x-amz-object-lock-retain-until-date`
  # headers on every immutable `v10/epochs/` checkpoint PutObject (`StringNotEqualsIfExists`
  # paired with explicit `Null = true` Deny so omitted headers can never bypass!).
  statement {
    sid    = "RequireObjectLockModeOnImmutableEpochs"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions   = ["s3:PutObject"]
    resources = ["${aws_s3_bucket.ixstore_v10.arn}/v10/epochs/*"]
    condition {
      test     = "StringNotEqualsIfExists"
      variable = "s3:object-lock-mode"
      values   = ["GOVERNANCE", "COMPLIANCE"]
    }
  }

  statement {
    sid    = "DenyMissingObjectLockModeOnImmutableEpochs"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions   = ["s3:PutObject"]
    resources = ["${aws_s3_bucket.ixstore_v10.arn}/v10/epochs/*"]
    condition {
      test     = "Null"
      variable = "s3:object-lock-mode"
      values   = ["true"]
    }
  }

  statement {
    sid    = "RequireObjectLockRetainUntilOnImmutableEpochs"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions   = ["s3:PutObject"]
    resources = ["${aws_s3_bucket.ixstore_v10.arn}/v10/epochs/*"]
    condition {
      test     = "Null"
      variable = "s3:object-lock-retain-until-date"
      values   = ["true"]
    }
  }

  statement {
    sid    = "DenyBypassingEpochGovernanceRetention"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions   = ["s3:BypassGovernanceRetention"]
    resources = ["${aws_s3_bucket.ixstore_v10.arn}/v10/epochs/*"]
  }
}

resource "aws_s3_bucket_policy" "ixstore_v10" {
  bucket = aws_s3_bucket.ixstore_v10.id
  policy = data.aws_iam_policy_document.ixstore_v10_policy.json
}

# -----------------------------------------------------------------------------
# 2. Nix / Lake Binary Cache Bucket
# -----------------------------------------------------------------------------

resource "aws_s3_bucket" "binary_cache" {
  bucket = "${var.bucket_name_prefix}-bincache-${data.aws_caller_identity.member.account_id}-${var.aws_region}"

  tags = {
    Name                  = "ixde-nix-lake-binary-cache"
    "ixde:DeletionPolicy" = "delete"
    "ixde:Protected"      = "true"
  }
}

resource "aws_s3_bucket_public_access_block" "binary_cache" {
  bucket                  = aws_s3_bucket.binary_cache.id
  block_public_acls       = true
  block_public_policy     = true
  ignore_public_acls      = true
  restrict_public_buckets = true
}

resource "aws_s3_bucket_server_side_encryption_configuration" "binary_cache" {
  bucket = aws_s3_bucket.binary_cache.id

  rule {
    apply_server_side_encryption_by_default {
      sse_algorithm     = "aws:kms"
      kms_master_key_id = aws_kms_key.ixde.arn
    }
    bucket_key_enabled = true
  }
}

resource "aws_s3_bucket_lifecycle_configuration" "binary_cache" {
  bucket = aws_s3_bucket.binary_cache.id

  rule {
    id     = "expire-binary-cache-60d"
    status = "Enabled"

    filter {}

    expiration {
      days = 60
    }

    abort_incomplete_multipart_upload {
      days_after_initiation = 1
    }
  }
}

data "aws_iam_policy_document" "binary_cache_tls_only" {
  statement {
    sid    = "DenyInsecureTransport"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions = ["s3:*"]
    resources = [
      aws_s3_bucket.binary_cache.arn,
      "${aws_s3_bucket.binary_cache.arn}/*",
    ]
    condition {
      test     = "Bool"
      variable = "aws:SecureTransport"
      values   = ["false"]
    }
  }

  statement {
    sid    = "RequireKmsEncryptionOnBinaryCachePut"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions   = ["s3:PutObject"]
    resources = ["${aws_s3_bucket.binary_cache.arn}/*"]
    condition {
      test     = "StringNotEqualsIfExists"
      variable = "s3:x-amz-server-side-encryption"
      values   = ["aws:kms"]
    }
  }

  statement {
    sid    = "DenyMissingKmsEncryptionOnBinaryCachePut"
    effect = "Deny"
    principals {
      type        = "*"
      identifiers = ["*"]
    }
    actions   = ["s3:PutObject"]
    resources = ["${aws_s3_bucket.binary_cache.arn}/*"]
    condition {
      test     = "Null"
      variable = "s3:x-amz-server-side-encryption"
      values   = ["true"]
    }
  }
}

resource "aws_s3_bucket_policy" "binary_cache" {
  bucket = aws_s3_bucket.binary_cache.id
  policy = data.aws_iam_policy_document.binary_cache_tls_only.json
}
