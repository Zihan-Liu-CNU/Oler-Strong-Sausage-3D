#!/usr/bin/env python3
"""Fetch the locked sources, verify their identities and check both main theorems."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LAKE = ROOT / ".lake"
LOCK = ROOT / "lake-manifest.json"
PACKAGES = LAKE / "packages"
UPSTREAM = PACKAGES / "OlerBoundary"
AUDIT = LAKE / "liu-audit"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(*cmd, capture=False, jobs=None):
    env = os.environ.copy()
    if jobs is not None:
        env["LEAN_NUM_THREADS"] = str(jobs)
    proc = subprocess.run(cmd, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE if capture else None)
    if proc.returncode:
        if proc.stdout:
            print(proc.stdout, file=sys.stderr)
        raise SystemExit(f"Command failed ({proc.returncode}): {' '.join(map(str, cmd[:5]))}")
    return proc.stdout.strip() if capture else None


def verify_sources(manifest):
    packages = manifest["packages"]
    require(len(packages) == 10, "Expected the ten pinned dependencies of this release.")
    for entry in packages:
        name = entry["name"]
        require(entry["type"] == "git", f"{name} must be a Git checkout.")
        path = PACKAGES / name
        require((path / ".git").exists(), f"Missing repository for {name}.")
        revision = run("git", "-C", path, "rev-parse", "HEAD", capture=True)
        require(revision == entry["rev"], f"Wrong revision for {name}: {revision}")
        run("git", "-C", path, "diff", "--quiet", "HEAD", "--")
        print(f"  {name} {revision}", flush=True)
    upstream_source = (UPSTREAM / "Kepler").resolve()
    seen = set()
    for row in (UPSTREAM / "certificates.sha256").read_text(encoding="utf-8").splitlines():
        expected, name = row.split()
        path = (UPSTREAM / name).resolve()
        require(path.is_relative_to(upstream_source) and path not in seen,
                f"Invalid certificate path: {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == expected,
                f"Certificate digest mismatch: {name}")
        seen.add(path)
    require(len(seen) == 2124, "Incomplete certificate list.")
    print(f"PASS  {len(packages)} locked revisions and {len(seen):,} certificate hashes.", flush=True)
    return sorted(p.relative_to(UPSTREAM.resolve()) for p in seen)


def verify_compiled(certificates):
    library = UPSTREAM / ".lake" / "build" / "lib" / "lean"
    for source in certificates:
        target = library / source.with_suffix(".olean")
        require(target.is_file() and target.stat().st_size > 0,
                f"Missing compiled certificate: {source}")
    print(f"PASS  All {len(certificates):,} certificate modules built.", flush=True)


def stage(name, jobs, *targets):
    """Always go through Lake. A prior log is never accepted as proof of success."""
    while True:
        log = AUDIT / f"{name}-{jobs}.log"
        print(f"Building {name} with LEAN_NUM_THREADS={jobs}. Log: {log.relative_to(ROOT)}", flush=True)
        env = dict(os.environ, LEAN_NUM_THREADS=str(jobs))
        with log.open("wb") as stream:
            proc = subprocess.run(["lake", "--no-cache", "build", *targets], cwd=ROOT,
                                  env=env, stdout=stream, stderr=subprocess.STDOUT)
        if proc.returncode == 0:
            return
        report = log.read_text(encoding="utf-8", errors="replace")
        killed = (proc.returncode in (-9, 137) or "Lean exited with code 137" in report
                  or "out of memory" in report.lower())
        if killed and jobs > 1:
            jobs = (jobs + 1) // 2
            print(f"A process was killed or reported low memory. Retrying {name} "
                  f"with {jobs} worker(s).", flush=True)
            continue
        print("\n".join(report.splitlines()[-30:]), file=sys.stderr)
        raise SystemExit(f"{name} failed. Inspect {log} and rerun without --fresh. "
                         "Use --jobs 1 if memory is tight.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="require an empty project build directory, without deleting anything")
    parser.add_argument("--check-inputs", action="store_true",
                        help="stop after toolchain, Git revision and certificate checks")
    parser.add_argument("--jobs", type=int, default=2, help="Lean worker count (default 2)")
    parser.add_argument("--build-mathlib", action="store_true",
                        help="skip the public Mathlib cache download and let Lake build missing modules")
    args = parser.parse_args()
    require(args.jobs > 0, "--jobs must be positive.")
    for exe in ("git", "lean", "lake", "bash"):
        require(shutil.which(exe), f"Missing {exe}. See the installation instructions in README.md.")
    if args.fresh:
        require(not LAKE.exists() or (LAKE.is_dir() and not any(LAKE.iterdir())),
                "--fresh needs an empty checkout. Extract a new copy or omit --fresh to resume.")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR",
                "LAKE_OVERRIDES", "LAKE_HOME", "MATHLIB_CACHE_GET_URL",
                "MATHLIB_CACHE_FROM", "MATHLIB_CACHE_GET_URLS"):
        os.environ.pop(key, None)
    os.environ["MATHLIB_CACHE_DIR"] = str(LAKE / "mathlib-downloads")
    os.environ["LEAN_NUM_THREADS"] = str(args.jobs)
    pinned = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = run("lean", "--version", capture=True)
    require(f"version {pinned}," in version, f"Expected Lean {pinned}, got {version}.")
    print(version, flush=True)
    lock_bytes = LOCK.read_bytes()
    run("lake", "--no-cache", "env", "lean", "--version")
    require(LOCK.read_bytes() == lock_bytes, "Lake changed the dependency lock.")
    certificates = verify_sources(json.loads(lock_bytes))
    if args.fresh:
        for folder in (UPSTREAM, ROOT):
            build = folder / ".lake" / "build"
            require(not any(build.rglob("*.olean")), f"Unexpected compiled module in {build}.")
    if args.check_inputs:
        print("Input checks only. The main proofs have not been run.")
        return
    AUDIT.mkdir(parents=True, exist_ok=True)
    (AUDIT / "complete").unlink(missing_ok=True)
    if not args.build_mathlib:
        modules = (ROOT / "mathlib-modules.txt").read_text().split()
        run("lake", "exe", "cache", "get", *modules)
    stage("intervals", min(args.jobs, 4), "+Packing.Coverage", "+Packing.Bridge")
    stage("certificates", args.jobs, "+Kepler.Graphs.StaticPeel.StaticCapstoneBridge",
          "+Kepler.LP.StaticBridge.AllHlpS7Static", "+Kepler.Nli.Assembly.NliLp",
          "+Kepler.Nli.Assembly.NliTskCell3", "+Kepler.Nli.Assembly.NliOx",
          "+Oler.PowerComplete", "+Oler.Attained", "+Verified.Archive", "+Verified.Scores")
    stage("nonlinear", min(args.jobs, 2), "+Kepler.Nli.Assembly.NliRest")
    stage("upstream", min(args.jobs, 2), "+Full")
    verify_compiled(certificates)
    run("bash", "VerifyFull.sh", jobs=min(args.jobs, 4))
    require((AUDIT / "complete").is_file(), "Missing the final audit marker.")
    require(LOCK.read_bytes() == lock_bytes, "The dependency lock changed during verification.")
    print("PASS  Reproduction completed with the original dependency lock.")


if __name__ == "__main__":
    main()
