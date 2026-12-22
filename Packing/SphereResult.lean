module

public import Packing.SphereGrowth

/-! # Isoperimetry, edge counts and the local criterion at critical sites by spherical rearrangement -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Liu.Link
open Oler MeasureTheory Layers Flux

theorem arc_isoperimetric : Triangle.ArcIso :=
  ArcTube.arc_iso Symmetrize.isoperimetry

theorem refined_bound {X : Finset Space} {p : Space}
    (hx : UnitSet X) (hp : p ∈ X) : Refined X p :=
  Seam.refined Symmetrize.isoperimetry hx hp

theorem north_verified : NorthCriterion :=
  Seam.north_criterion Symmetrize.isoperimetry

theorem boundary_verified : BoundaryCriterion :=
  from_flux_and_north Transport.critical north_verified

theorem parallel_of_bending (h : Bending) : ParallelLaw :=
  ⟨Symmetrize.isoperimetry,Meridian.smooth,h⟩

theorem Results.bending (H : Results) (hb : Bending)
    {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty) {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/Real.sqrt 2 < volume.real (parallel X r) :=
  H.single_level Symmetrize.isoperimetry hb Transport.upper_at_R hx hne hr

end Liu.Link
