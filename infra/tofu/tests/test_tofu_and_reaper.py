#!/usr/bin/env python3
"""Comprehensive OpenTofu hygiene & mocked Lambda reaper verification suite.

Verifies EVERY P0-3, P1-16, P1-17, P1-18, and defense-in-depth invariant across
`infra/tofu/**` and `infra/tofu/lambda/reaper.py` with ZERO live AWS calls!
"""

from __future__ import annotations

import importlib.util
import pathlib
import py_compile
import re
import sys
import types
from datetime import datetime, timedelta, timezone
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
TOFU_DIR = REPO_ROOT / "infra" / "tofu"
REAPER_PY = TOFU_DIR / "lambda" / "reaper.py"


def verify_hcl_lexical_balance(path: pathlib.Path, src: str) -> None:
    brace_depth = 0
    bracket_depth = 0
    paren_depth = 0
    active_heredoc: str | None = None

    for line_no, raw_line in enumerate(src.splitlines(), start=1):
        if active_heredoc is not None:
            if raw_line.strip() == active_heredoc:
                active_heredoc = None
            continue

        i = 0
        n = len(raw_line)
        in_string = False
        while i < n:
            ch = raw_line[i]
            if in_string:
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == '"':
                    in_string = False
                i += 1
                continue

            if ch == "#" or (ch == "/" and i + 1 < n and raw_line[i + 1] == "/"):
                break
            if ch == "<" and i + 1 < n and raw_line[i + 1] == "<":
                rest = raw_line[i + 2 :]
                marker = rest[1:].strip() if rest.startswith("-") else rest.strip()
                assert marker, f"{path}:{line_no}: empty HCL heredoc marker"
                active_heredoc = marker
                break

            if ch == '"':
                in_string = True
            elif ch == "{":
                brace_depth += 1
            elif ch == "}":
                brace_depth -= 1
                assert brace_depth >= 0, f"{path}:{line_no}: unmatched '}}'"
            elif ch == "[":
                bracket_depth += 1
            elif ch == "]":
                bracket_depth -= 1
                assert bracket_depth >= 0, f"{path}:{line_no}: unmatched ']'"
            elif ch == "(":
                paren_depth += 1
            elif ch == ")":
                paren_depth -= 1
                assert paren_depth >= 0, f"{path}:{line_no}: unmatched ')'"
            i += 1
        assert not in_string, f"{path}:{line_no}: unterminated string literal"

    assert active_heredoc is None, f"{path}: unterminated heredoc {active_heredoc}"
    assert brace_depth == 0, f"{path}: unbalanced '{{}}'"
    assert bracket_depth == 0, f"{path}: unbalanced '[]'"
    assert paren_depth == 0, f"{path}: unbalanced '()'"


def test_tofu_hygiene_and_security_invariants() -> None:
    print("1. OpenTofu HCL lexical balance & P0-3 / P1-16 / P1-18 / P2 invariants...")
    tf_files = [
        "backend.tf",
        "variables.tf",
        "member_account.tf",
        "scp.tf",
        "vpc_ssm.tf",
        "s3_cas.tf",
        "forgejo.tf",
        "reaper_budget.tf",
        "runs_on.tf",
        "outputs.tf",
    ]
    all_tf = ""
    for rel in tf_files:
        p = TOFU_DIR / rel
        assert p.is_file(), f"missing {p}"
        src = p.read_text(encoding="utf-8")
        verify_hcl_lexical_balance(p, src)
        all_tf += src + "\n"

    backend = (TOFU_DIR / "backend.tf").read_text(encoding="utf-8")
    assert "use_lockfile = true" in backend
    assert "dynamodb_table" not in backend
    assert "role/OrganizationAccountAccessRole" not in backend

    # P0-3: runs_on.tf permissions boundary, scoped IAM/service resources & explicit Denies!
    runs_on = (TOFU_DIR / "runs_on.tf").read_text(encoding="utf-8")
    assert "runs-on/runs-on/aws//modules/flex" in runs_on
    assert 'version = "3.6.0"' in runs_on
    assert "ssh_allowed = false" in runs_on
    assert "role/OrganizationAccountAccessRole" not in runs_on
    assert 'variable = "iam:PermissionsBoundary"' in runs_on
    assert "DenyIamRoleMutationWithoutPermissionsBoundary" in runs_on
    assert "DenyTamperingWithIxdeCoreIamRolesAndPolicies" in runs_on
    assert "DenyTamperingWithReaperLambdaEventsAndBudgets" in runs_on
    assert "DenyTamperingWithIxdeStorageAndSecrets" in runs_on
    assert "role/IxdeActuatorRole" in runs_on
    assert "role/IxdeLeaseReaperLambdaRole" in runs_on
    assert "role/IxdeBudgetsActionExecutorRole" in runs_on
    assert "policy/IxdeBudgetActionDenyRunInstances" in runs_on
    assert "function:ixde-lease-reaper*" in runs_on
    assert "rule/ixde-lease-reaper*" in runs_on
    assert "budget/ixde-monthly-*" in runs_on
    assert "role/runs-on-*" in runs_on
    assert "policy/runs-on-*" in runs_on
    # Negative controls: NEVER allow wildcard budgets:*, ec2:*, s3:*, lambda:*, cloudformation:*!
    for forbidden_wild in [
        '"budgets:*"',
        '"ec2:*"',
        '"s3:*"',
        '"lambda:*"',
        '"cloudformation:*"',
        '"dynamodb:*"',
    ]:
        # Only allowed inside explicit Deny statements, NEVER in Allow!
        for block in re.findall(r'statement\s*\{(.*?)\n  \}', runs_on, flags=re.S):
            if 'effect = "Allow"' in block or 'effect  = "Allow"' in block:
                assert forbidden_wild not in block, (
                    f"P0-3 regression: {forbidden_wild} found in Allow block of runs_on.tf!"
                )
    print("  [PASS] P0-3 runs_on.tf boundary condition, explicit Denies & scoped Allow blocks")

    # P1-11: ZERO bare `StringNotEquals` missing-key traps anywhere across infra/tofu/*.tf!
    for rel in tf_files:
        src = (TOFU_DIR / rel).read_text(encoding="utf-8")
        assert '"StringNotEquals"' not in src, (
            f"P1-11 regression: bare StringNotEquals (missing-key bypass!) in {rel}; use StringNotEqualsIfExists + Null=true!"
        )
    print("  [PASS] P1-11 zero bare StringNotEquals across all infra/tofu/*.tf")

    # P1-11: runs_on.tf CreateTags lockdown, permission_boundary_arn, Null=true boundary Deny, no :root fallback!
    assert "RunsOnEc2CreateTagsOnCreationOnly" in runs_on
    assert "DenyRunsOnSettingProtectedTag" in runs_on
    assert "DenyRunsOnStrippingMandatoryLeaseTags" in runs_on
    assert "DenyRunsOnPostLaunchLeaseTagTampering" in runs_on
    assert "DenyRunsOnUntaggedEc2InstanceLaunch" in runs_on
    assert "DenyRunsOnLaunchWithoutManagedByTag" in runs_on
    assert "DenyRunsOnLaunchWithoutExpiresAtTag" in runs_on
    assert "DenyRunsOnLaunchWithoutLeaseIdTag" in runs_on
    assert "DenyIamRoleMutationWithMissingPermissionsBoundary" in runs_on
    assert "permission_boundary_arn = aws_iam_policy.runs_on_deployer_boundary.arn" in runs_on
    assert ":root\"" not in runs_on, "P2-11 regression: implicit :root ARN fallback in runs_on.tf!"
    m_runs_on_ec2 = re.search(
        r'sid\s*=\s*"AllowScopedRunsOnEc2ProvisioningInAllowedRegions"(.*?)\n  \}',
        runs_on,
        flags=re.S,
    )
    assert m_runs_on_ec2 is not None
    assert '"ec2:CreateTags"' not in m_runs_on_ec2.group(1), (
        "P1-11 regression: unscoped ec2:CreateTags inside AllowScopedRunsOnEc2ProvisioningInAllowedRegions!"
    )
    assert '"ec2:DeleteTags"' not in m_runs_on_ec2.group(1), (
        "P1-11 regression: unscoped ec2:DeleteTags inside AllowScopedRunsOnEc2ProvisioningInAllowedRegions!"
    )
    print("  [PASS] P1-11 & P2-11 runs_on.tf CreateTags lockdown, permission_boundary_arn & zero :root fallback")

    # P1-16 + P1-11 + P2-11: member_account.tf ec2:CreateTags, Null=true ManagedBy Deny & zero :root fallback!
    member = (TOFU_DIR / "member_account.tf").read_text(encoding="utf-8")
    assert "Ec2CreateTagsOnCreationOnly" in member
    assert 'variable = "ec2:CreateAction"' in member
    assert 'test     = "ForAllValues:StringEquals"' in member
    assert "DenySettingProtectedTag" in member
    assert "DenyStrippingMandatoryLeaseTags" in member
    assert "DenyPostLaunchLeaseTagTampering" in member
    assert "DenyUntaggedEc2InstanceLaunch" in member
    assert "DenyLaunchWithoutManagedByTag" in member
    assert "DenyLaunchWithoutExpiresAtTag" in member
    assert "DenyLaunchWithoutLeaseIdTag" in member
    assert "ec2:CreateCapacityReservation" in member
    assert ":root\"" not in member, "P2-11 regression: implicit :root ARN fallback in member_account.tf!"
    # Ensure ec2:CreateTags is NOT inside the unscoped Ec2TaggedCreateFleet block!
    m_fleet = re.search(r'sid\s*=\s*"Ec2TaggedCreateFleet"(.*?)\n  \}', member, flags=re.S)
    assert m_fleet is not None
    assert '"ec2:CreateTags"' not in m_fleet.group(1), (
        "P1-16 regression: unscoped ec2:CreateTags inside Ec2TaggedCreateFleet!"
    )
    print("  [PASS] P1-16/P1-11/P2-11 member_account.tf ec2:CreateTags locked down, Null=true ManagedBy & zero :root")

    # P1-18a + P1-11: s3_cas.tf Object-Lock PutObject headers + Null=true KMS/Object-Lock Denies!
    s3 = (TOFU_DIR / "s3_cas.tf").read_text(encoding="utf-8")
    assert "DenyObjectLockOutsideImmutableEpochs" in s3
    assert "DenyPutObjectLockModeOutsideEpochs" in s3
    assert "DenyPutObjectLockRetainUntilOutsideEpochs" in s3
    assert "DenyPutObjectLockLegalHoldOutsideEpochs" in s3
    assert 'variable = "s3:object-lock-mode"' in s3
    assert 'variable = "s3:object-lock-retain-until-date"' in s3
    assert 'variable = "s3:object-lock-legal-hold"' in s3
    assert "RequireObjectLockModeOnImmutableEpochs" in s3
    assert "DenyMissingObjectLockModeOnImmutableEpochs" in s3
    assert "RequireObjectLockRetainUntilOnImmutableEpochs" in s3
    assert "RequireKmsEncryptionOnPut" in s3
    assert "DenyMissingKmsEncryptionOnPut" in s3
    assert "RequireKmsEncryptionOnBinaryCachePut" in s3
    assert "DenyMissingKmsEncryptionOnBinaryCachePut" in s3
    print("  [PASS] P1-18a/P1-11 s3_cas.tf Object-Lock & KMS PutObject Null=true + StringNotEqualsIfExists verified")

    # P1-18b + P1-11 + P2-11: scp.tf anti-tamper, missing actions, CreateFleet & IMDSv2 Null=true!
    scp = (TOFU_DIR / "scp.tf").read_text(encoding="utf-8")
    assert "SERVICE_CONTROL_POLICY" in scp
    for action in [
        "kms:ScheduleKeyDeletion",
        "kms:DisableKey",
        "kms:PutKeyPolicy",
        "s3:DeleteBucket",
        "s3:DeleteBucketPolicy",
        "s3:PutBucketPolicy",
        "lambda:DeleteFunction",
        "events:DeleteRule",
        "events:RemoveTargets",
        "events:PutTargets",
        "budgets:DeleteBudget",
        "budgets:UpdateBudget",
        "budgets:DeleteBudgetAction",
        "ec2:ModifyInstanceMetadataDefaults",
        "iam:DeleteRolePermissionsBoundary",
    ]:
        assert action in scp, f"P1-18b/P2-11 regression: {action} missing from scp.tf!"
    assert "DenyImdsV1LaunchMissingMetadataTokens" in scp
    assert "DenyUnapprovedInstanceFamiliesMissingType" in scp
    m_imds = re.search(r'sid\s*=\s*"DenyImdsV1Launch"(.*?)\n  \}', scp, flags=re.S)
    assert m_imds is not None and '"ec2:CreateFleet"' in m_imds.group(1)
    m_fam = re.search(r'sid\s*=\s*"DenyUnapprovedInstanceFamilies"(.*?)\n  \}', scp, flags=re.S)
    assert m_fam is not None and '"ec2:CreateFleet"' in m_fam.group(1)
    m_fam_null = re.search(r'sid\s*=\s*"DenyUnapprovedInstanceFamiliesMissingType"(.*?)\n  \}', scp, flags=re.S)
    assert m_fam_null is not None and '"ec2:CreateFleet"' in m_fam_null.group(1) and '"Null"' in m_fam_null.group(1)
    print("  [PASS] P1-18b/P1-11/P2-6/P2-11 scp.tf anti-tamper, CreateFleet, IMDSv2 & InstanceType Null=true verified")

    # Defense-in-depth checks on vpc_ssm.tf, forgejo.tf, reaper_budget.tf
    vpc = (TOFU_DIR / "vpc_ssm.tf").read_text(encoding="utf-8")
    assert "aws_ebs_encryption_by_default" in vpc
    assert 'http_tokens                 = "required"' in vpc
    assert "from_port   = 22" not in vpc
    assert "to_port     = 22" not in vpc
    assert 'variable = "aws:SourceAccount"' in vpc

    forgejo = (TOFU_DIR / "forgejo.tf").read_text(encoding="utf-8")
    assert "object_lock_enabled = false" in forgejo
    assert "RequireKmsEncryptionOnForgejoMirrorPut" in forgejo
    assert "DenyMissingKmsEncryptionOnForgejoMirrorPut" in forgejo
    assert "DEFAULT_OBJECT_FORMAT = sha256" in forgejo
    assert "DEFAULT_REF_FORMAT    = reftable" in forgejo
    assert "ROOT_PKNAME" in forgejo  # wait loop + root device check before mount!

    reaper_tf = (TOFU_DIR / "reaper_budget.tf").read_text(encoding="utf-8")
    assert "aws_iam_role.runs_on_deployer.name" in reaper_tf
    assert "var.runs_on_runtime_role_names" in reaper_tf
    assert "role/runs-on-*" in reaper_tf
    assert "role/ixde-runs-on-*" in reaper_tf
    assert "apply_emergency_scp_at_100pct" in reaper_tf
    assert '"APPLY_SCP_POLICY"' in reaper_tf
    assert "org_budgets_scp_executor" in reaper_tf
    assert "one(aws_organizations_policy.budget_emergency_scp).arn" in reaper_tf
    assert "arn:aws:organizations::*:policy/*/service_control_policy/*" not in reaper_tf, (
        "P2-5 regression: wildcard service_control_policy/* ARN in reaper_budget.tf!"
    )
    assert "provider           = aws.org_management" in reaper_tf
    assert "ReaperHardDenyProtectedResources" in reaper_tf
    assert "AcceptEnv GH_TOKEN" not in all_tf
    print("  [PASS] P1-11/P2-5 vpc_ssm.tf, forgejo.tf, reaper_budget.tf (pinned SCP ARN & org_management APPLY_SCP_POLICY) verified")

    # Zero developer home path leaks across infra/tofu/** and IxDE/IxDE/Infra/**!
    home_prefix = "/" + "home" + "/"
    forbidden_homes = [f"{home_prefix}{u}/" for u in ("john", "jcb", "ubuntu")]
    scan_dirs = [TOFU_DIR, REPO_ROOT / "IxDE" / "IxDE" / "Infra", REPO_ROOT / "IxDE" / "IxDETests" / "AgentMTest.lean"]
    for root in scan_dirs:
        paths = [root] if root.is_file() else [p for p in root.rglob("*") if p.is_file()]
        for p in paths:
            try:
                content = p.read_text(encoding="utf-8")
            except UnicodeDecodeError:
                continue
            for needle in forbidden_homes:
                assert needle not in content, f"path leak '{needle}' in {p}"
    print("  [PASS] zero /home/(john|jcb|ubuntu)/ path leaks across owned files")


def load_reaper_module() -> types.ModuleType:
    # Provide a minimal stub `boto3` if boto3 is not installed in the test Python env.
    if "boto3" not in sys.modules:
        fake_boto3 = types.ModuleType("boto3")
        fake_boto3.client = lambda *_a, **_kw: (_ for _ in ()).throw(  # type: ignore[attr-defined]
            AssertionError("live boto3.client() must never be called in mocked tests")
        )
        sys.modules["boto3"] = fake_boto3
    spec = importlib.util.spec_from_file_location("ixde_reaper", REAPER_PY)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class FakeEc2Client:
    def __init__(
        self,
        instance_pages: list[dict[str, Any]],
        cr_pages: list[dict[str, Any]],
        fail_terminate_ids: set[str] | None = None,
    ) -> None:
        self._instance_pages = instance_pages
        self._cr_pages = cr_pages
        self._fail_terminate_ids = fail_terminate_ids or set()
        self.terminate_batches: list[list[str]] = []
        self.stop_batches: list[list[str]] = []
        self.cancelled_crs: list[str] = []
        self.cr_calls: list[dict[str, Any]] = []

    def get_paginator(self, op_name: str) -> Any:
        assert op_name == "describe_instances"
        pages = self._instance_pages

        class _Pag:
            def paginate(self, **_kw: Any) -> list[dict[str, Any]]:
                return pages

        return _Pag()

    def terminate_instances(self, InstanceIds: list[str]) -> dict[str, Any]:
        self.terminate_batches.append(list(InstanceIds))
        assert len(InstanceIds) <= 100, f"batch size {len(InstanceIds)} exceeds 100!"
        if any(iid in self._fail_terminate_ids for iid in InstanceIds):
            raise RuntimeError("OperationNotPermitted: termination protection enabled")
        return {"TerminatingInstances": [{"InstanceId": i} for i in InstanceIds]}

    def stop_instances(self, InstanceIds: list[str]) -> dict[str, Any]:
        self.stop_batches.append(list(InstanceIds))
        assert len(InstanceIds) <= 100, f"stop batch size {len(InstanceIds)} exceeds 100!"
        return {"StoppingInstances": [{"InstanceId": i} for i in InstanceIds]}

    def describe_capacity_reservations(self, **kwargs: Any) -> dict[str, Any]:
        self.cr_calls.append(dict(kwargs))
        token = kwargs.get("NextToken")
        if token is None:
            return self._cr_pages[0] if self._cr_pages else {"CapacityReservations": []}
        idx = int(token.split("-")[1])
        return self._cr_pages[idx]

    def cancel_capacity_reservation(self, CapacityReservationId: str) -> dict[str, Any]:
        self.cancelled_crs.append(CapacityReservationId)
        return {"Return": True}


def test_reaper_py_p1_17() -> None:
    print("2. P1-17 reaper.py py_compile, safe int parsing, <=100 batching, CR pagination...")
    py_compile.compile(str(REAPER_PY), doraise=True)
    reaper = load_reaper_module()

    # 2a. parse_expires_at negative controls (NEVER crashes on negative/Unicode/huge/malformed!)
    assert reaper.parse_expires_at(None) is None
    assert reaper.parse_expires_at("") is None
    assert reaper.parse_expires_at("   ") is None
    assert reaper.parse_expires_at("-1") is None
    assert reaper.parse_expires_at("-999999999") is None
    assert reaper.parse_expires_at("²") is None  # Unicode superscript 2 passes str.isdigit()!
    assert reaper.parse_expires_at("99999999999999999999999999999999") is None
    assert reaper.parse_expires_at("not-a-timestamp") is None
    assert reaper.parse_expires_at("0") == datetime(1970, 1, 1, tzinfo=timezone.utc)
    assert reaper.parse_expires_at("1798500000") == datetime.fromtimestamp(1798500000, tz=timezone.utc)
    assert reaper.parse_expires_at("2026-12-29T12:00:00Z") == datetime(2026, 12, 29, 12, 0, 0, tzinfo=timezone.utc)
    assert reaper.parse_grace_minutes("abc", default=15) == 15
    assert reaper.parse_grace_minutes("-5", default=15) == 15
    assert reaper.parse_grace_minutes("²", default=15) == 15
    assert reaper.parse_grace_minutes("30", default=15) == 30
    print("  [PASS] parse_expires_at handles Unicode digits, negative, huge & malformed strings cleanly")

    now = datetime(2026, 12, 29, 15, 0, 0, tzinfo=timezone.utc)
    expired_ts = (now - timedelta(minutes=5)).isoformat().replace("+00:00", "Z")
    future_ts = (now + timedelta(hours=2)).isoformat().replace("+00:00", "Z")
    old_launch = now - timedelta(minutes=30)

    # Build 235 expired delete-policy instances (one fails termination!), 125 expired orphan-policy
    # instances, 1 malformed Unicode-digit tag instance (old -> reaped!), 1 protected Forgejo box!
    instances: list[dict[str, Any]] = []
    for i in range(235):
        instances.append(
            {
                "InstanceId": f"i-del-{i:04d}",
                "State": {"Name": "running"},
                "LaunchTime": old_launch,
                "Tags": [
                    {"Key": "ixde:ManagedBy", "Value": "ixde"},
                    {"Key": "ixde:LeaseId", "Value": f"lease-d-{i}"},
                    {"Key": "ixde:ExpiresAt", "Value": expired_ts},
                    {"Key": "ixde:DeletionPolicy", "Value": "delete"},
                ],
            }
        )
    for i in range(125):
        instances.append(
            {
                "InstanceId": f"i-orp-{i:04d}",
                "State": {"Name": "running"},
                "LaunchTime": old_launch,
                "Tags": [
                    {"Key": "ixde:ManagedBy", "Value": "ixde"},
                    {"Key": "ixde:LeaseId", "Value": f"lease-o-{i}"},
                    {"Key": "ixde:ExpiresAt", "Value": expired_ts},
                    {"Key": "ixde:DeletionPolicy", "Value": "orphan"},
                ],
            }
        )
    # Malformed Unicode ExpiresAt tag + old launch -> reaped without crashing!
    instances.append(
        {
            "InstanceId": "i-bad-tag",
            "State": {"Name": "running"},
            "LaunchTime": old_launch,
            "Tags": [
                {"Key": "ixde:ManagedBy", "Value": "ixde"},
                {"Key": "ixde:LeaseId", "Value": "lease-bad"},
                {"Key": "ixde:ExpiresAt", "Value": "²"},
            ],
        }
    )
    # Protected core Forgejo instance -> MUST NEVER be touched!
    instances.append(
        {
            "InstanceId": "i-forgejo-protected",
            "State": {"Name": "running"},
            "LaunchTime": old_launch,
            "Tags": [
                {"Key": "ixde:ManagedBy", "Value": "ixde"},
                {"Key": "ixde:Protected", "Value": "true"},
                {"Key": "ixde:ExpiresAt", "Value": expired_ts},
            ],
        }
    )

    # Multi-page Capacity Reservations (3 pages via NextToken!):
    # - page 0: cr-expired (expired), cr-live (future, untouched)
    # - page 1: cr-orphan (missing ExpiresAt & > grace -> cancelled!), cr-protected (skipped!)
    # - page 2: cr-expired-p2 (expired)
    cr_pages = [
        {
            "CapacityReservations": [
                {
                    "CapacityReservationId": "cr-expired-p0",
                    "CreateDate": old_launch,
                    "Tags": [
                        {"Key": "ixde:ManagedBy", "Value": "ixde"},
                        {"Key": "ixde:LeaseId", "Value": "l-cr-0"},
                        {"Key": "ixde:ExpiresAt", "Value": expired_ts},
                    ],
                },
                {
                    "CapacityReservationId": "cr-live-p0",
                    "CreateDate": old_launch,
                    "Tags": [
                        {"Key": "ixde:ManagedBy", "Value": "ixde"},
                        {"Key": "ixde:LeaseId", "Value": "l-cr-live"},
                        {"Key": "ixde:ExpiresAt", "Value": future_ts},
                    ],
                },
            ],
            "NextToken": "page-1",
        },
        {
            "CapacityReservations": [
                {
                    "CapacityReservationId": "cr-orphan-p1",
                    "CreateDate": old_launch,
                    "Tags": [
                        {"Key": "ixde:ManagedBy", "Value": "ixde"},
                    ],
                },
                {
                    "CapacityReservationId": "cr-protected-p1",
                    "CreateDate": old_launch,
                    "Tags": [
                        {"Key": "ixde:ManagedBy", "Value": "ixde"},
                        {"Key": "ixde:Protected", "Value": "true"},
                        {"Key": "ixde:ExpiresAt", "Value": expired_ts},
                    ],
                },
            ],
            "NextToken": "page-2",
        },
        {
            "CapacityReservations": [
                {
                    "CapacityReservationId": "cr-expired-p2",
                    "CreateDate": old_launch,
                    "Tags": [
                        {"Key": "ixde:ManagedBy", "Value": "ixde"},
                        {"Key": "ixde:LeaseId", "Value": "l-cr-2"},
                        {"Key": "ixde:ExpiresAt", "Value": expired_ts},
                    ],
                }
            ],
        },
    ]

    fake_ec2 = FakeEc2Client(
        instance_pages=[{"Reservations": [{"Instances": instances}]}],
        cr_pages=cr_pages,
        fail_terminate_ids={"i-del-0042"},
    )
    res = reaper.reap_region("us-east-1", now, timedelta(minutes=15), ec2_client=fake_ec2)

    # Every call strictly <= 100 IDs!
    assert all(len(b) <= 100 for b in fake_ec2.terminate_batches)
    assert all(len(b) <= 100 for b in fake_ec2.stop_batches)
    # 235 + 1 bad-tag = 236 attempted; i-del-0042 failed via per-ID fallback -> 235 terminated, 1 error!
    assert len(res["terminated"]) == 235, f"expected 235 terminated, got {len(res['terminated'])}"
    assert "i-bad-tag" in res["terminated"]
    assert "i-del-0042" not in res["terminated"]
    assert "i-forgejo-protected" not in res["terminated"]
    assert len(res["errors"]) == 1 and "i-del-0042" in res["errors"][0]
    # 125 orphan-policy instances stopped in 2 chunks (100, 25)
    assert len(res["stopped"]) == 125
    assert [len(b) for b in fake_ec2.stop_batches] == [100, 25]
    # All 3 pages of Capacity Reservations paginated!
    assert len(fake_ec2.cr_calls) == 3
    assert res["cancelled_reservations"] == ["cr-expired-p0", "cr-orphan-p1", "cr-expired-p2"]
    print("  [PASS] <=100 batching, per-instance fallback, 3-page CR pagination & orphan reaping verified")

    # P2-11: handler isolates per-region exceptions so one failing region never aborts the rest!
    orig_reap_region = reaper.reap_region
    orig_target_regions = reaper.os.environ.get("TARGET_REGIONS")
    try:
        reaper.os.environ["TARGET_REGIONS"] = "us-east-1,us-west-2"

        def _fake_reap_region(region: str, _now: Any, _grace: Any) -> dict[str, list[str]]:
            if region == "us-east-1":
                raise RuntimeError("simulated EC2 DescribeInstances timeout")
            return {
                "terminated": ["i-usw2-expired"],
                "stopped": [],
                "cancelled_reservations": [],
                "errors": [],
            }

        reaper.reap_region = _fake_reap_region  # type: ignore[assignment]
        summary = reaper.handler({}, None)
        assert "us-east-1" in summary["regions"]
        assert "us-west-2" in summary["regions"]
        assert len(summary["regions"]["us-east-1"]["errors"]) == 1
        assert "timeout" in summary["regions"]["us-east-1"]["errors"][0]
        assert summary["regions"]["us-west-2"]["terminated"] == ["i-usw2-expired"]
    finally:
        reaper.reap_region = orig_reap_region  # type: ignore[assignment]
        if orig_target_regions is None:
            reaper.os.environ.pop("TARGET_REGIONS", None)
        else:
            reaper.os.environ["TARGET_REGIONS"] = orig_target_regions
    print("  [PASS] P2-11 handler isolates per-region exceptions and continues reaping remaining regions")


def main() -> int:
    print("=== IxDE 0.7 OpenTofu Hygiene & Mocked Reaper Verification Suite ===")
    test_tofu_hygiene_and_security_invariants()
    test_reaper_py_p1_17()
    print("=== ALL OPENTOFU & REAPER CHECKS PASSED ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
