"""IxDE 0.7 Out-of-Band 10-Minute EC2 & Capacity Reservation Lease Reaper.

Closes `terraform-server`'s silent runaway billing bugs:
- Enforces mandatory finite `ixde:ExpiresAt` (RFC 3339 UTC or integer Unix epoch)
  on every non-protected instance in the dedicated IxDE member account.
- Respects `ixde:DeletionPolicy`:
  * `delete` (default) -> `TerminateInstances` (also frees EBS storage billing!)
  * `orphan` -> `StopInstances` when running (preserves volume for inspection)
- Reaps orphaned `ixde:ManagedBy=ixde` instances missing `ixde:ExpiresAt` or
  `ixde:LeaseId` after `ORPHAN_GRACE_MINUTES`.
- Cancels expired `ixde:ManagedBy=ixde` Capacity Reservations.
- Never touches resources tagged `ixde:Protected=true` (e.g., private Forgejo).
"""

from __future__ import annotations

import os
from datetime import datetime, timedelta, timezone
from typing import Any

import boto3


def parse_expires_at(raw: str | None) -> datetime | None:
    """Parse `ixde:ExpiresAt` from RFC 3339 UTC or Unix epoch seconds."""
    if not raw:
        return None
    val = raw.strip()
    if val.isdigit():
        return datetime.fromtimestamp(int(val), tz=timezone.utc)
    if val.endswith("Z"):
        val = val[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(val)
        return dt if dt.tzinfo is not None else dt.replace(tzinfo=timezone.utc)
    except ValueError:
        return None


def tags_map(raw_tags: list[dict[str, str]] | None) -> dict[str, str]:
    return {t["Key"]: t["Value"] for t in (raw_tags or []) if "Key" in t and "Value" in t}


def reap_region(region: str, now: datetime, grace: timedelta) -> dict[str, list[str]]:
    ec2 = boto3.client("ec2", region_name=region)
    terminated: list[str] = []
    stopped: list[str] = []
    cancelled_reservations: list[str] = []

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
        ec2.terminate_instances(InstanceIds=to_terminate)
        terminated.extend(to_terminate)
    if to_stop:
        ec2.stop_instances(InstanceIds=to_stop)
        stopped.extend(to_stop)

    # Cancel expired ixde-managed Capacity Reservations.
    cr_resp = ec2.describe_capacity_reservations(
        Filters=[
            {"Name": "state", "Values": ["active", "pending"]},
            {"Name": "tag:ixde:ManagedBy", "Values": ["ixde"]},
        ]
    )
    for cr in cr_resp.get("CapacityReservations", []):
        cr_id = cr["CapacityReservationId"]
        tags = tags_map(cr.get("Tags"))
        expires_at = parse_expires_at(tags.get("ixde:ExpiresAt"))
        if expires_at is not None and now >= expires_at:
            ec2.cancel_capacity_reservation(CapacityReservationId=cr_id)
            cancelled_reservations.append(cr_id)

    return {
        "terminated": terminated,
        "stopped": stopped,
        "cancelled_reservations": cancelled_reservations,
    }


def handler(event: dict[str, Any], _context: Any) -> dict[str, Any]:
    now = datetime.now(timezone.utc)
    grace_minutes = int(os.environ.get("ORPHAN_GRACE_MINUTES", "15"))
    grace = timedelta(minutes=grace_minutes)
    regions_raw = os.environ.get("TARGET_REGIONS", "us-east-1")
    regions = [r.strip() for r in regions_raw.split(",") if r.strip()]

    summary: dict[str, Any] = {"timestamp": now.isoformat(), "regions": {}}
    for region in regions:
        summary["regions"][region] = reap_region(region, now, grace)
    return summary
