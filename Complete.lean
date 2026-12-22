module

public import Full
public import Packing.LayerResult

/-! Main entry point. Full comes from the pinned OlerBoundary revision and imports the Kepler certificates. -/

public theorem Liu.Link.established : Liu.Link.Results :=
  Liu.Link.from_prior Oler.weighted_kissing Oler.saturated_scores

/-- Theorem B with both upstream estimates supplied by Full. -/
public theorem Liu.Link.theoremB : Liu.Link.TheoremB :=
  Liu.Link.prior_B Oler.weighted_kissing Oler.saturated_scores

open Oler MeasureTheory Real Metric
open scoped Pointwise

public theorem Liu.Paper.strong_sausage
    {X : Finset Space} (hne : X.Nonempty)
    (hx : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) {r : ℝ} (hr : 0 < r) :
    let W := volume.real (convexHull ℝ (X : Set Space) + closedBall 0 r)
    π*r^2*((X.card:ℝ)-1+4*r/3) ≤ W ∨ (X.card:ℝ)/√2 < W :=
  Liu.Link.theoremB hne hx hr

/-- Finite local balance used in Theorem A. -/
public theorem Liu.Paper.finite_local_balance {Y : Finset Space} (hy : UnitSet Y) :
    Liu.Fold.Chamber.Split.FiniteBalance Y :=
  Liu.Fold.Chamber.Split.finite_balance Oler.weighted_kissing Oler.saturated_scores hy


open Liu.Fold Liu.Fold.Flat Liu.Fold.Chamber.Split in
/-- The multi-window construction for Theorem A, compatible with the boundary charts below. -/
public theorem Liu.Paper.atlas {K : Set Space} {Y : Finset Space} {t B C L : ℝ}
    (hk : Body K) (hy : Fits K t Y) (a : Charts K t B C) (hl : 6912 ≤ L) :
    Nonempty (Atlas (dilate K t) Y L) :=
  atlas_exists Oler.weighted_kissing Oler.saturated_scores hk hy a hl

open Liu.Fold Liu.Fold.Flat Liu.Fold.Chamber.Split in
/-- Windows and boundary charts for Theorem A, prior to the local comparison across windows. -/
public theorem Liu.Paper.rim_system
    {K : Set Space} {Y : Finset Space} {r s t C : ℝ} {l : ℕ}
    (hk : Body K) (hr : 0 < r) (hrs : r < s) (h : Roundness r s K)
    (ht : 1 ≤ t) (hy : Fits K t Y) (hl : 6912 ≤ l)
    (a : Charts K t (100*l) C) :
    ∃ v : Atlas (dilate K t) Y l, Rim.Coherent v ∧
      ∃ w : v.Rim (Oler.S K*t^2) (Rim.rate C*t),
        (v.edge w).Z - 0.96*(v.edge w).T ≤
          2/√3*(Oler.S K*t^2) - 0.04*(v.edge w).total + Rim.rate C*t ∧
        ∀ j ∉ a.J, Rim.flux v j = 0 :=
  Rim.system Oler.weighted_kissing Oler.saturated_scores hk hr hrs h ht hy hl a

/-! # Theorems A and B and their conjunction with both inputs supplied by Full -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Oler Real MeasureTheory Metric

theorem Liu.Link.theoremA : Liu.Link.TheoremA :=
  Liu.Link.prior_A Oler.weighted_kissing Oler.saturated_scores

theorem Liu.Link.both : Liu.Link.TheoremA ∧ Liu.Link.TheoremB :=
  ⟨Liu.Link.theoremA,Liu.Link.theoremB⟩

theorem Liu.Paper.linear_oler {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Space, IsCompact K → Convex ℝ K →
      (∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) →
      ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
        √2 * volume.real K * t^3 + (surfaceMeasure K).real Set.univ / √3 * t^2 + C*t :=
  Liu.Link.theoremA hr hrs
