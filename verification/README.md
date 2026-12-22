# Verification record

The [reproduction guide](REPRODUCE.md) describes a first build and how to resume it. The test started on Linux x86_64 with [Lean 4.37.1](versions.txt) already installed. The source ZIP was extracted without Git history or a `.lake/` directory. The build used an empty home directory and an empty download cache. Lake fetched all ten repositories at the commits in [lake-manifest.json](../lake-manifest.json). The lock file remained byte-for-byte unchanged.

On 21 December 2026, the first run took about 4 hours 42 minutes, including dependency downloads, a lower-parallelism retry and a restart. It used up to eight Lean workers. The wrapper defaults to two, so timings can differ substantially.

The test downloaded 3,389 public Mathlib cache files for the [226 requested modules](../mathlib-modules.txt) and their dependencies. No compiled project or OlerBoundary modules were present at the start. This test requires network access. It does not cover installing Lean or compiling all of Mathlib from source.

| Check | Result |
| --- | --- |
| Locked sources | All ten Git revisions matched. All 2,124 upstream certificate hashes matched. |
| Source build | Lake built all 2,967 upstream modules required by `Full`, including every hashed certificate. The build of `Complete` produced 100 local modules. |
| [Independent formulas](../CheckAB.lean) | Both examples type-checked against the two projections of `Liu.Link.both`. |
| [Final axiom audit](axioms.txt) | All 12 declarations used only `propext`, `Classical.choice` and `Quot.sound`. |
| [Intermediate audit](../AuditKernel.lean) | All 163 checks passed with the same allowlist. |
| Kernel replay | `leanchecker` replayed all 103 modules of `Packing` and separately checked `Full` and `Complete`. |
| [Section 13](section13.tsv) | The paper, Python and Lean agree on all 24 rows and 2,864 accepted intervals. |
| Global enumeration | 17,697 retained pairs. The minimum rounded down to millionths is 1,300 at $(n,j)=(20,6)$. |

The cold build used staged Lake commands and `VerifyFull.sh` from the original archive. The wrapper passed its input checks in a fresh Git archive with an empty download cache. Its full run in resume mode used the outputs of the cold build. It repeated the formula checks, axiom audit and final replay. The formula and axiom reports matched the first run byte for byte.

The local table is transcribed from page 29. The value `inf` in the last group denotes the unbounded range. Both programs encode this upper endpoint as zero. Page 30 reports the total and the separate global enumeration. The global minimum is a bound on the scalar expression in (12.7).

## Reproduce the results

Run these commands from a new extraction. Omit `--fresh` to resume an existing build.

```bash
python3 -I scripts/reproduce.py --fresh
python3 -I scripts/check_tables.py --lean
lake build Packing
lake env lean AuditKernel.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Full
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Packing
```

The first command saves stage logs and proof reports under `.lake/liu-audit/`. Its success marker is written only after the current audit and replay pass. The second command evaluates both verifiers and checks the table and global statistics. Python and the checked-in results are independent of the proof terms.

## Extended checks

- `bash RunAudit.sh` checks the local development and replays the `Packing` modules.
- `bash RunAudit.sh full` also checks the intermediate Kepler entry points and runs the final verification.
- `bash AuditDelta.sh` replays the [six layer modules](layer-modules.txt), `PairViaTsk` and [14 selected upstream modules](upstream-sample.txt). The two lists are inputs to the script.
- `lake env lean --run CompareAPI.lean PATH_TO_BASELINE` compares public signatures and definition bodies with a trusted build of an earlier version. Build `Packing Complete WithOler` in both directories before comparing.

These extended commands can take considerably longer. Replay of a named module checks the declarations of that module in its imported environment. The release check did not individually replay every transitive dependency.

## Source integrity

The PDF and Python verifier are unchanged from the manuscript distribution. To check both from the repository root on Linux, run `sha256sum -c verification/manuscript.sha256`.

All 123 Lean files, the Lake configuration and the dependency lock are byte-identical to the original English release. A local Git export retained all 150 files, including the hidden Git configuration files and scalar workflow. The earlier comparison with the optimized Lean baseline matched 5,128 public signatures across the local modules and entry points, 1,379 definition bodies, both proposition definitions and the five main proof terms. The declaration counts concern those modules only. They exclude imported upstream declarations.
