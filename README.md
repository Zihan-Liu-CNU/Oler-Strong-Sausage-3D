# Oler and strong sausage bounds in three dimensions

**Zihan Liu · Capital Normal University · 20 December 2026**

[Read the paper](paper/finite-local-balance.pdf) · [Follow the proofs](PROOFS.md) · [Review the checks](verification/README.md) · [Cite the manuscript](CITATION.bib)

This repository accompanies *Finite Local Balance, an Optimal Linear Oler Remainder and the Strong Sausage Conjecture in Three Dimensions*. It contains the manuscript, its standalone Python verifier and the Lean 4 proofs of the two inequalities on page 1.

| Statement | Lean declaration | Where to start |
| --- | --- | --- |
| Theorem A, linear Oler remainder (1.1) | `Liu.Paper.linear_oler` | [Uniform bound](Packing/LayerResult.lean) |
| Theorem B, strong sausage bound (1.2) | `Liu.Paper.strong_sausage` | [Parallel volume](Packing/TurnResult.lean) |
| Both inequalities | `Liu.Link.both` | [Final proofs](Complete.lean) |

[CheckAB.lean](CheckAB.lean) writes out both statements independently of the named propositions and proves them by projecting the two components of `Liu.Link.both`.

## Run the scalar checks

From the repository root, use Python 3.10 or later. The verifier uses only the standard library.

```sh
python3 -I verify_packing.py
```

A successful run ends with `PASS`. Section 13 checks the margins and polynomial identity for Theorem A and the numerical inequalities for Theorem B. To compare all 24 table rows and the global minimum with the manuscript, run `python3 -I scripts/check_tables.py`. The GitHub Actions workflow runs this Python comparison.

## Reproduce both Lean proofs from a new checkout

Use the repository root, the directory containing `lean-toolchain`. A ZIP downloaded from GitHub works without a top-level Git history. Install Git, Bash, Python 3.10 or later, and [elan](https://github.com/leanprover/elan) with the `lean` and `lake` commands on your PATH. On Windows use a Linux environment such as WSL. The release was tested on Linux x86_64.

```bash
python3 -I scripts/reproduce.py --fresh
```

This command requires an empty or absent `.lake/` and never deletes an existing build. It selects Lean 4.37.1, downloads the ten locked Git dependencies and checks their commits and all 2,124 upstream certificate hashes. It fetches public Mathlib artifacts into the project, builds the local interval proofs, compiles the required OlerBoundary and Kepler modules from source and runs [VerifyFull.sh](VerifyFull.sh). No private cache, access token or previous checkout is needed. The first run requires network access.

Allow several hours for the first build and plan for about 20 GiB of free disk space, including the toolchain. Keep the project directory intact if interrupted. To resume with a single worker on a memory-constrained machine, run the following command.

```bash
python3 -I scripts/reproduce.py --jobs 1
```

Look for **both** the theorem type `Liu.Link.TheoremA ∧ Liu.Link.TheoremB` and a final `PASS` after kernel replay. The [reproduction guide](verification/REPRODUCE.md) gives manual commands, disk and memory notes, the exact success criteria and troubleshooting steps.

### Repeat the final checks

```bash
bash VerifyFull.sh
```

The final script builds `Complete`, checks the displayed inequalities, audits dependencies and replays the final module using `leanchecker`. Plain `lake build` targets the local library `Packing`, where `Liu.Link.prior_AB` has two explicit upstream hypotheses. `Complete` supplies both proofs from the pinned [OlerBoundary](https://github.com/Zihan-Liu-CNU/oler-strong-kepler/tree/21807c03609aff74dbe4bc202e37106c7cc8f704) dependency.

### Use the theorems

```lean
import Complete

#check Liu.Paper.linear_oler
#check Liu.Paper.strong_sausage
#check Liu.Link.both
#print axioms Liu.Link.both
```

The joint theorem has type `Liu.Link.TheoremA ∧ Liu.Link.TheoremB`. The [recorded audit](verification/axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound` for both main results and their conjunction.

## Repository guide

- [PROOFS.md](PROOFS.md) connects the paper's sections to the Lean definitions and proofs.
- [Packing/](Packing/) contains the geometric arguments and numerical certificates. [MODULES.tsv](MODULES.tsv) maps earlier module names to their current locations.
- [verification/](verification/README.md) contains the key results, versions and instructions for extended audits. Detailed build output stays under `.lake/`.
- [Kepler-LICENSE.txt](Kepler-LICENSE.txt) preserves the license notice for the Kepler material. Its scope is limited to that material.
