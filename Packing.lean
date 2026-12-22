module

public import Packing.LayerResult
public import Packing.PositiveFlux
public import Packing.FoldBalance
public import Packing.WallMeasure

/-!
# LiuPacking

This module exports the local theory. The theorem Liu.Link.prior_AB still takes the two upstream
results as arguments. Import Complete for the unconditional statement Liu.Link.both.

For Theorem A, see Liu.Fold.Chamber.Split.finite_balance, Liu.Fold.Flat.lemma41 and
Liu.Fold.Align.layer_estimate. For Theorem B, see Liu.Link.Flux.formula_7_2,
Liu.Link.Seam.degree_bound, Liu.Link.Bend.bending and Liu.Link.sausage.

Section 13 uses Liu.Checks. The real inequality (12.7) is Liu.B.global_12_7.
-/
