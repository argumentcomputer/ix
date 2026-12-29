"""IxDE 0.7 Out-of-Band 10-Minute EC2 & Capacity Reservation Lease Reaper.

Closes `terraform-server`'s silent runaway billing bugs:
- Enforces mandatory finite `ixde:ExpiresAt` (RFC 3339 UTC or non-negative ASCII
  Unix epoch seconds) on every non-protected instance in the dedicated IxDE
  member account.
- Respects `ixde:DeletionPolicy`:
  * `delete` (default) -> `TerminateInstances` (also frees EBS storage billing!)
  * `orphan` -> `StopInstances` when running (preserves volume for inspection)
- Chunks `terminate_instances` / `stop_instances` batches (<= 100 IDs/call) with
  per-instance fallback so one protected/stale box never aborts the batch.
- Reaps orphaned `ixde:ManagedBy=ixde` instances and Capacity Reservations
  missing valid `ixde:ExpiresAt` or `ixde:LeaseId` after `ORPHAN_GRACE_MINUTES`.
- Paginates `describe_capacity_reservations` via `NextToken` and cancels expired
  or orphaned `ixde:ManagedBy=ixde` Capacity Reservations.
- Never touches resources tagged `ixde:Protected=true` (e.g., private Forgejo).
"""

from __future__ import annotations

import os
from collections.abc import Callable, Iterator
from datetime import datetime, timedelta, timezone
from typing import Any

import boto3

# AWS EC2 TerminateInstances/StopInstances batch limit (strictly <= 100/call).
MAX_EC2_BATCH_SIZE = 100


def parse_expires_at(raw: str | None) -> datetime | None:
    """Safely parse `ixde:ExpiresAt` from RFC 3339 UTC or non-negative ASCII epoch seconds.

    Rejects negative integers, non-ASCII Unicode digits (e.g. '²'), out-of-range
    timestamps, and malformed strings by returning `None` without raising.
    """
    if not isinstance(raw, str):
        return None
    val = raw.strip()
    if not val:
        return None

    # Handle integer forms (including optional +/- sign) strictly in ASCII without crashing.
    if val.isascii() and (
        val.isdigit() or (len(val) > 1 and val[0] in "+-" and val[1:].isdigit())
    ):
        try:
            epoch = int(val, 10)
            if epoch < 0:
                return None
            return datetime.fromtimestamp(epoch, tz=timezone.utc)
        except (ValueError, OverflowError, OSError):
            return None

    if val.endswith("Z"):
        val = val[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(val)
        return dt if dt.tzinfo is not None else dt.replace(tzinfo=timezone.utc)
    except (ValueError, OverflowError, OSError):
        return None


def parse_grace_minutes(raw: str | None, default: int = 15) -> int:
    """Safely parse non-negative `ORPHAN_GRACE_MINUTES` from environment."""
    if not isinstance(raw, str):
        return default
    val = raw.strip()
    if not val or not val.isascii() or not val.isdigit():
        return default
    try:
        minutes = int(val, 10)
        return min(minutes, 10_080)  # Cap at 7 days so misconfig cannot disable reaping.
    except (ValueError, OverflowError):
        return default


def tags_map(raw_tags: list[dict[str, str]] | None) -> dict[str, str]:
    return {
        t["Key"]: t["Value"]
        for t in (raw_tags or [])
        if isinstance(t, dict) and "Key" in t and "Value" in t
    }


def _chunks(items: list[str], size: int = MAX_EC2_BATCH_SIZE) -> Iterator[list[str]]:
    step = max(1, min(size, MAX_EC2_BATCH_SIZE))
    for idx in range(0, len(items), step):
        yield items[idx : idx + step]


def _batch_ec2_action(
    action_fn: Callable[[list[str]], Any],
    instance_ids: list[str],
    succeeded: list[str],
    errors: list[str],
    batch_size: int = MAX_EC2_BATCH_SIZE,
) -> None:
    """Execute a batched EC2 action (<= 100 IDs/call) with per-ID fallback on error."""
    for chunk in _chunks(instance_ids, batch_size):
        try:
            action_fn(chunk)
            succeeded.extend(chunk)
        except Exception:
            for iid in chunk:
                try:
                    action_fn([iid])
                    succeeded.append(iid)
                except Exception as exc:
                    errors.append(f"{iid}: {exc}")


def _iter_capacity_reservations(ec2: Any) -> Iterator[dict[str, Any]]:
    """Paginate `describe_capacity_reservations` cleanly via `NextToken`."""
    filters = [
        {"Name": "state", "Values": ["active", "pending"]},
        {"Name": "tag:ixde:ManagedBy", "Values": ["ixde"]},
    ]
    next_token: str | None = None
    seen_tokens: set[str] = set()
    while True:
        kwargs: dict[str, Any] = {"Filters": filters, "MaxResults": 100}
        if next_token is not None:
            kwargs["NextToken"] = next_token
        resp = ec2.describe_capacity_reservations(**kwargs)
        for cr in resp.get("CapacityReservations", []):
            yield cr
        next_token = resp.get("NextToken")
        if not next_token or next_token in seen_tokens:
            break
        seen_tokens.add(next_token)


def reap_region(
    region: str,
    now: datetime,
    grace: timedelta,
    ec2_client: Any | None = None,
) -> dict[str, list[str]]:
    ec2 = ec2_client if ec2_client is not None else boto3.client("ec2", region_name=region)
    terminated: list[str] = []
    stopped: list[str] = []
    cancelled_reservations: list[str] = []
    errors: list[str] = []

    paginator = ec2.get_paginator("describe_instances")
    pages = paginator.paginate(
        Filters=[
            {
                "Name": "instance-state-name",
                "Values": ["pending", "running", "stopping", "stopped"],
            }
        ]
    )

    to_terminate: list[str] = []
    to_stop: list[str] = []

    for page in pages:
        for res in page.get("Reservations", []):
            for inst in res.get("Instances", []):
                iid = inst["InstanceId"]
                state = inst.get("State", {}).get("Name", "")
                tags = tags_map(inst.get("Tags"))

                # Never reap protected core infrastructure (e.g. Forgejo).
                if tags.get("ixde:Protected") == "true":
                    continue

                managed_by = tags.get("ixde:ManagedBy", "")
                if managed_by != "ixde":
                    # Only inspect ixde hot-plane instances; leave tofu/runs-on core untouched
                    # unless explicitly tagged with ixde:ExpiresAt.
                    if "ixde:ExpiresAt" not in tags:
                        continue

                deletion_policy = tags.get("ixde:DeletionPolicy", "delete")
                expires_at = parse_expires_at(tags.get("ixde:ExpiresAt"))
                lease_id = tags.get("ixde:LeaseId", "").strip()
                launch_time = inst.get("LaunchTime")
                if isinstance(launch_time, datetime) and launch_time.tzinfo is None:
                    launch_time = launch_time.replace(tzinfo=timezone.utc)

                expired = expires_at is not None and now >= expires_at
                missing_mandatory = (expires_at is None or not lease_id) and (
                    isinstance(launch_time, datetime) and (now - launch_time) >= grace
                )

                if expired or missing_mandatory:
                    if deletion_policy == "orphan":
                        if state in ("pending", "running"):
                            to_stop.append(iid)
                    else:
                        to_terminate.append(iid)

    if to_terminate:
        _batch_ec2_action(
            lambda ids: ec2.terminate_instances(InstanceIds=ids),
            to_terminate,
            terminated,
            errors,
        )
    if to_stop:
        _batch_ec2_action(
            lambda ids: ec2.stop_instances(InstanceIds=ids),
            to_stop,
            stopped,
            errors,
        )

    # Paginate and cancel expired OR orphaned ixde-managed Capacity Reservations.
    for cr in _iter_capacity_reservations(ec2):
        cr_id = cr["CapacityReservationId"]
        tags = tags_map(cr.get("Tags"))
        if tags.get("ixde:Protected") == "true":
            continue
        expires_at = parse_expires_at(tags.get("ixde:ExpiresAt"))
        lease_id = tags.get("ixde:LeaseId", "").strip()
        create_date = cr.get("CreateDate")
        if isinstance(create_date, datetime) and create_date.tzinfo is None:
            create_date = create_date.replace(tzinfo=timezone.utc)

        expired = expires_at is not None and now >= expires_at
        missing_mandatory = (expires_at is None or not lease_id) and (
            isinstance(create_date, datetime) and (now - create_date) >= grace
        )

        if expired or missing_mandatory:
            try:
                ec2.cancel_capacity_reservation(CapacityReservationId=cr_id)
                cancelled_reservations.append(cr_id)
            except Exception as exc:
                errors.append(f"{cr_id}: {exc}")

    return {
        "terminated": terminated,
        "stopped": stopped,
        "cancelled_reservations": cancelled_reservations,
        "errors": errors,
    }


def handler(event: dict[str, Any], _context: Any) -> dict[str, Any]:
    now = datetime.now(timezone.utc)
    grace_minutes = parse_grace_minutes(os.environ.get("ORPHAN_GRACE_MINUTES"), default=15)
    grace = timedelta(minutes=grace_minutes)
    regions_raw = os.environ.get("TARGET_REGIONS", "us-east-1")
    regions = [r.strip() for r in regions_raw.split(",") if r.strip()]

    summary: dict[str, Any] = {"timestamp": now.isoformat(), "regions": {}}
    for region in regions:
        try:
            summary["regions"][region] = reap_region(region, now, grace)
        except Exception as exc:
            summary["regions"][region] = {
                "terminated": [],
                "stopped": [],
                "cancelled_reservations": [],
                "errors": [f"region {region}: {exc}"],
            }
    return summary
