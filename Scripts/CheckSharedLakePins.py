"""Reject conflicting checkouts in a packagesDir shared by Lake projects."""

import json
import tomllib
from pathlib import Path


def check(root: Path) -> None:
    cargo = tomllib.loads((root / "Cargo.toml").read_text())
    rust = cargo["workspace"]["dependencies"]["multi-stark"]
    deps = json.loads((root / "lake-manifest.json").read_text())["packages"]
    for name in ("certifri", "certifri-proofs"):
        lean = next(item for item in deps if item["name"].strip("«»") == name)
        if (lean["rev"] != rust["rev"] or
                lean["url"].removesuffix(".git") != rust["git"].removesuffix(".git")):
            raise SystemExit(f"{name} and Rust multi-stark must use the same repository and revision")
    pins = {}
    manifests = [root / "lake-manifest.json", *sorted(root.glob("*/lake-manifest.json"))]
    for manifest in manifests:
        if manifest.parent.is_symlink():
            continue
        data = json.loads(manifest.read_text())
        directory = (manifest.parent / data["packagesDir"]).resolve()
        for package in data["packages"]:
            if package["type"] != "git":
                continue
            key = directory, package["name"]
            checkout = (package["url"], package["rev"], package.get("subDir"))
            source, expected = pins.setdefault(key, (manifest, checkout))
            if checkout != expected:
                raise SystemExit(
                    f"Conflicting pins for {key[1]} in {directory}\n"
                    f"  {source} pins {expected}\n  {manifest} pins {checkout}"
                )


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[1])
