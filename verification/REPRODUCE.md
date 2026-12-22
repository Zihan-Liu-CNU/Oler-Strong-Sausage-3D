# Reproducing Theorems A and B

[Project overview](../README.md) · [Proof guide](../PROOFS.md) · [Verification record](README.md)

## Starting point

Extract the source ZIP into a new directory. Open a terminal in the directory containing `lakefile.toml` and `lean-toolchain`. Use a case-sensitive filesystem. Install Git, Bash, Python 3.10 or newer and Lean 4.37.1. With [elan](https://github.com/leanprover/elan), running `lean --version` in this directory selects the toolchain named in `lean-toolchain`. Keep `lake-manifest.json` as distributed. Running `lake update` would intentionally re-resolve dependency versions.

The three distinct inputs are the Lean toolchain, the Git sources pinned in the manifest and public Mathlib build products. The repository includes the local proofs and scripts. GitHub and the Lean and Mathlib distribution services supply the external dependencies. No pre-existing project cache is assumed.

| Command | What it checks |
| --- | --- |
| `python3 -I scripts/reproduce.py --fresh` | Full first run, refusing to overwrite or reuse any existing project build. |
| `python3 -I scripts/reproduce.py --check-inputs` | Download missing repositories and verify toolchain, commits and certificate hashes. This creates `.lake/` and stops before proving A or B. |
| `python3 -I scripts/reproduce.py` | Resume the same run, including after an input-only check. Lake validates existing build targets. |
| `python3 -I scripts/reproduce.py --jobs 1` | Reduce parallelism for the original run or a retry. |
| `bash VerifyFull.sh` | Rebuild the final target if needed, then run both theorem checks, the axiom audit and final kernel replay. |

The upstream repository has its own toolchain file. Stay in this repository's root so the root manifest selects Mathlib v4.37.1 and the root toolchain selects Lean 4.37.1. Entering the upstream directory and building it as a separate project would change the version selection.

## Manual route

The following commands expose the core steps. They can also be used without the Python wrapper. The wrapper adds source checks and splits the same dependency graph into restartable stages.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=2
lean --version
lake --version
lake exe cache get $(cat mathlib-modules.txt)
lake --no-cache build +Full
bash VerifyFull.sh
```

The Mathlib command downloads the selected public cache and its dependency closure. To skip that download on a new checkout, the wrapper accepts `--build-mathlib`. That route lets Lake compile missing Mathlib modules and can require substantially more time and storage. The release test used the normal public Mathlib download.

## What counts as success

1. The wrapper checks that Lake built all 2,124 hashed certificate modules. [Complete.lean](../Complete.lean) builds against the upstream `Full` module.
2. [CheckAB.lean](../CheckAB.lean) checks both displayed formulas independently against the joint theorem.
3. [AuditComplete.lean](../AuditComplete.lean) checks the upstream inputs, the two results, their conjunction and intermediate declarations. Its allowlist is `propext`, `Classical.choice` and `Quot.sound`.
4. `leanchecker --verbose Complete` exits successfully and reports `replaying Complete`. The final script then writes `.lake/liu-audit/complete`.

The expected joint declaration and dependency report include these lines.

```text
PASS  All 2,124 certificate modules built.
Liu.Link.both : Liu.Link.TheoremA ∧ Liu.Link.TheoremB
'Liu.Link.both' depends on axioms: [propext, Classical.choice, Quot.sound]
replaying Complete
PASS  Theorems A and B, upstream dependencies and Complete replay.
PASS  Reproduction completed with the original dependency lock.
```

The proof does not read the checked-in verification reports or the Python numerical output. Running only the Python scalar checks, the GitHub Actions scalar workflow or the default `Packing` target does not establish either final declaration.

## Resources and recovery

- Budget about 20 GiB of free disk space including the toolchain and temporary work files. The release build occupied over 9 GiB in `.lake/` alone. This is a planning estimate, not a hard minimum.
- The default wrapper uses two workers. Four Lean processes exited with code 137 during an eight-worker stress test and all four modules built successfully on retry with four workers. The nonlinear certificates and interval reductions can use substantial memory. The wrapper limits parallelism separately for those stages. If a staged build reports a killed Lean process (exit 137) or an out-of-memory error, the wrapper halves its worker count and retries until it succeeds or reaches one worker. The final check must still pass. If the system terminates the wrapper itself or the last attempt fails, close other memory-intensive applications and resume with `--jobs 1`.
- A network failure can interrupt Git or the Mathlib cache fetch. Once connectivity is restored, rerun the wrapper without `--fresh`. No cleanup is needed for completed modules.
- If a commit or certificate hash does not match, check the named checkout for local edits. Use a fresh extraction to compare. Do not bypass the check or change the pinned revision to obtain a passing result.
- Progress and errors go to `.lake/liu-audit/` in the current directory. Inspect the stage log named by the script. The final replay uses a single worker and checks the declarations of `Complete` in their imported environment.
