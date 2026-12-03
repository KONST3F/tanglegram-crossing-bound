"""Verify the Lean project, optionally using an existing Mathlib package cache."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".lake" / "build" / "lib" / "lean"


def command(args, env=None) -> None:
    subprocess.run(args, cwd=ROOT, env=env, check=True)


def module_sources():
    imports = re.findall(r"^import (Tanglegrams\.\w+)$", (ROOT / "Tanglegrams.lean").read_text(),
                         flags=re.MULTILINE)
    return [ROOT.joinpath(*name.split(".")).with_suffix(".lean") for name in imports]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, help="existing Mathlib Lake package directory")
    parser.add_argument("--lean", default="lean", help="Lean executable for cache mode")
    args = parser.parse_args()
    sources = module_sources()
    audit = ROOT / "Tanglegrams" / "Verification.lean"
    unlisted = set(audit.parent.glob("*.lean")) - {*sources, audit}
    if unlisted:
        parser.exit(1, "Unlisted Lean modules: " + ", ".join(sorted(path.name for path in unlisted)) + "\n")
    for path in sources:
        # An exported problem statement intentionally has a proof hole. Development
        # modules should never acquire such a hole or a new mathematical axiom.
        source = path.read_text(encoding="utf-8")
        statements = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
        statements = re.sub(r"--[^\n]*", "", statements)
        if re.search(r"\b(?:sorry|admit|axiom)\b", statements):
            parser.exit(1, f"Unexpected proof hole or axiom in {path.name}\n")
    command([sys.executable, "-B", "export_statement.py", "--check"])
    if args.packages is None:
        command(["lake", "build"])
        command(["lake", "env", "lean", "Tanglegrams/Verification.lean"])
        return
    packages = args.packages.resolve()
    if not (packages / "mathlib" / ".lake" / "build" / "lib" / "lean").is_dir():
        parser.exit(1, f"Mathlib object files not found in {packages}\n")
    env = os.environ.copy()
    objects = [p / ".lake" / "build" / "lib" / "lean" for p in packages.iterdir()]
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in (BUILD, *objects))
    for path in [*sources, ROOT / "Tanglegrams.lean"]:
        output = BUILD / path.relative_to(ROOT).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        command([args.lean, "-o", str(output), str(path)], env)
    command([args.lean, "Tanglegrams/Verification.lean"], env)


if __name__ == "__main__":
    main()
