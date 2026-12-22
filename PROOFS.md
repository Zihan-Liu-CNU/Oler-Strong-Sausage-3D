# From the manuscript to Lean

[Manuscript](paper/finite-local-balance.pdf) · [Independent formula checks](CheckAB.lean) · [Main entry point](Complete.lean)

The two proofs start from the same finite local balance. The proof of (1.1) keeps the signed local terms through folding and cancellation. The proof of (1.2) retains contributions from short edges and exposed directions. Neither main inequality is used to prove the other.

## Shared inputs

[Complete.lean](Complete.lean) imports `Full` and applies `Oler.weighted_kissing` and `Oler.saturated_scores` to the local derivations. Their proofs come from the pinned upstream project. The resulting declarations have no parameters for either estimate.

| Paper | Lean source | Role |
| --- | --- | --- |
| Section 2 and Appendix A | [Geometric](Packing/Geometric.lean) | Connect the upstream mesh and finite balance to unit-separated configurations. |
| Section 3 | [WallPatch](Packing/WallPatch.lean), [WallRooms](Packing/WallRooms.lean), [WallResult](Packing/WallResult.lean) | Clip cells along walls and assemble the local measures in `Liu.Fold.Chamber.Split.finite_balance`. |
| Both conclusions | [LayerResult](Packing/LayerResult.lean), [Complete](Complete.lean) | Combine the two local results and instantiate the upstream hypotheses. |

## Theorem A · Equation (1.1)

For fixed positive radii $r < s$, one nonnegative constant $C$ works for every compact convex body $K$ between concentric closed balls of those radii and for every $t \ge 1$.

$$
N_K(t) \le \sqrt{2}\,V(K)t^3 + \frac{S(K)}{\sqrt{3}}t^2 + Ct.
$$

In [the Lean statement](Packing/LayerResult.lean), the existential quantifier for $C$ precedes the quantifiers for $K$ and $t$. Both balls use the same center, which encodes the allowed translation. The upstream `Oler.NK` takes the supremum of attainable finite cardinalities. Surface area uses the upstream normalization of two-dimensional Hausdorff measure on the boundary.

| Paper | Lean source | What to inspect |
| --- | --- | --- |
| Sections 3–4 | [LocalWindows](Packing/LocalWindows.lean), [RimStable](Packing/RimStable.lean) | Summable flatness errors and compatible boundary charts. |
| Section 5 | [LayerLift](Packing/LayerLift.lean), [LayerTrace](Packing/LayerTrace.lean) | Recover six near contacts and retain a first layer in a limiting configuration. |
| Section 5 | [LayerIdentify](Packing/LayerIdentify.lean), [LayerInduct](Packing/LayerInduct.lean), [LayerConclude](Packing/LayerConclude.lean) | Identify the neighboring triangles, propagate the layer and prove `Liu.Fold.Align.layer_estimate`. |
| Section 6 | [FoldMarks](Packing/FoldMarks.lean), [FoldActive](Packing/FoldActive.lean), [FoldLow](Packing/FoldLow.lean) | Regroup marked measures, fold windows and control low-loss sites. |
| Scalar estimates | [Arithmetic](Packing/Arithmetic.lean) | Check the margins, absorb the errors and extend the estimate to all scales. |

The manuscript discusses optimality separately on page 3. The polynomial identity in its tetrahedral example is `Liu.A.tetrahedron`. The exported Theorem A is the upper bound (1.1).

## Theorem B · Equation (1.2)

Let $X$ be a nonempty finite set of $n$ sites with pairwise distances at least one. For $r>0$, let $W(r)$ be the volume of the convex hull of $X$ plus the closed ball of radius $r$. The [Lean statement](Packing/TurnResult.lean) preserves the strict inequality in the second alternative.

$$
\pi r^2\left(n-1+\frac{4r}{3}\right) \le W(r)
\quad\text{or}\quad
\frac{n}{\sqrt{2}} < W(r).
$$

| Paper | Lean source | What to inspect |
| --- | --- | --- |
| Section 7 | [Endpoint](Packing/Endpoint.lean), [Formula](Packing/Formula.lean), [Sausage](Packing/Sausage.lean) | Steiner coefficients, site contributions and induction at the threshold radius. |
| Section 8 | [SingleLevel](Packing/SingleLevel.lean), [UpperFlux](Packing/UpperFlux.lean), [TurnBending](Packing/TurnBending.lean) | Cap areas, flux estimates and second variation. |
| Section 9 | [GraphArea](Packing/GraphArea.lean), [LensBound](Packing/LensBound.lean), [SeamBound](Packing/SeamBound.lean) | Weighted directions, lens area and the improved edge count. |
| Sections 10–11 | [ExteriorScore](Packing/ExteriorScore.lean), [IsoPrimitive](Packing/IsoPrimitive.lean), [HeavySelection](Packing/HeavySelection.lean) | Retain the exterior angle and transfer interval bounds to real contact weights. |
| Section 12 | [Certificate](Packing/Certificate.lean), [Conclusion](Packing/Conclusion.lean) | Integer certificates, the real inequality `Liu.B.global_12_7` and the final sum. |
| Section 13 | [Checks](Packing/Checks.lean), [Series](Packing/Series.lean), [Bridge](Packing/Bridge.lean), [Coverage](Packing/Coverage.lean) | Fixed-point enclosures, real semantics, radius groups and kernel-checked coverage. |

## What the numerical checks establish

The 24 local rows are split across `Packing/KernelRows1.lean` through `Packing/KernelRows6.lean`. Each row uses `decide +kernel`. The theorem `Liu.Checks.local_table` assembles the rows and `Liu.Checks.local_coverage` supplies coverage for real weights in the initial intervals.

The reported global minimum of 0.001300 is a numerical check. The real theorem for (12.7) proves the required strict bound of 0.0012 with a separate integer certificate. [Diagnostics.lean](Diagnostics.lean) contains five optional `native_decide` regression tests and is outside the import graph of both main proofs.

The joint theorem covers (1.1) and (1.2). For example, the parameter identity following (1.2) on page 1 is a consequence discussed in the paper and is separate from the Lean statement. The Python verifier checks scalar estimates independently of the Lean proof.
