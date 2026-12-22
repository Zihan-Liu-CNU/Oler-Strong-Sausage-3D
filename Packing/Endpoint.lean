module

public import Packing.Scaling
public import Oler.Sections

/-!
## Steiner — Steiner formula for finite hulls in three dimensions

Ball bounds on the cubic coefficient also cover degenerate hulls.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Pointwise Classical RealInnerProductSpace Topology
namespace Liu.Link
open Oler MeasureTheory Real Metric Finset Filter

theorem ball_volume (z : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall z r) = 4*π/3*r^3 := by
  have h := Oler.Edge.full_ball
  rw [volume.addHaar_real_closedBall 0 zero_le_one,one_pow,one_mul] at h
  have hv : volume.real (ball (0:Space) 1) = 4*π/3 := by linarith
  rw [volume.addHaar_real_closedBall z hr,hv,show Module.finrank ℝ Space = 3 from
    finrank_euclideanSpace_fin,mul_comm]

theorem ball_in_parallel {X : Finset Space} {p : Space} (hp : p ∈ Tube.hull X) (r : ℝ) :
    closedBall p r ⊆ parallel X r := by
  intro x hx
  exact Set.mem_add.mpr ⟨p,hp,x-p,by simpa [mem_closedBall,dist_eq_norm] using hx,by abel⟩

namespace Tube
variable {X : Finset Space}

theorem sandwich (hne : X.Nonempty) :
    ∃ D : ℝ, ∀ r : ℝ, 0 < r →
      4*π/3*r^3 ≤ volume.real (parallel X r) ∧
      volume.real (parallel X r) ≤ 4*π/3*(D+r)^3 := by
  obtain ⟨p,hp⟩ := hne
  have h : p ∈ hull X := subset_convexHull ℝ _ hp
  obtain ⟨D,hD⟩ := (X.finite_toSet.isCompact_convexHull ℝ).isBounded.subset_closedBall (0:Space)
  have hpos := (dist_nonneg.trans (mem_closedBall.mp (hD h)))
  refine ⟨D,fun r hr => ?_⟩
  rw [← ball_volume p hr.le,← ball_volume 0 (add_nonneg hpos hr.le)]
  refine ⟨measureReal_mono (ball_in_parallel h r) (parallel_compact X r).measure_lt_top.ne,
    measureReal_mono ?_ measure_closedBall_lt_top.ne⟩
  intro x hx
  obtain ⟨q,hq,z,hz,rfl⟩ := Set.mem_add.mp hx
  simpa [mem_closedBall] using (norm_add_le q z).trans
    (add_le_add (show ‖q‖ ≤ D by simpa [mem_closedBall] using hD hq)
      (show ‖z‖ ≤ r by simpa [mem_closedBall] using hz))

theorem cubic (hne : X.Nonempty) : coeff X 3 = 4*π/3 := by
  obtain ⟨D,hD⟩ := sandwich hne
  let f (t : ℝ) := coeff X 0*t^3+coeff X 1*t^2+coeff X 2*t+coeff X 3
  let g (t : ℝ) := 4*π/3*(D*t+1)^3
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (coeff X 3)) := by
    have ht : Continuous f := by unfold f; fun_prop
    simpa [f] using (ht.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))).tendsto
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (4*π/3)) := by
    have ht : Continuous g := by unfold g; fun_prop
    simpa [g] using (ht.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))).tendsto
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 4*π/3 ≤ f t ∧ f t ≤ g t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have he : f t = volume.real (parallel X t⁻¹)*t^3 := by
      rw [polynomial hne (inv_pos.mpr ht)]
      unfold f
      field_simp
    rw [he]
    obtain ⟨lo,hi⟩ := hD t⁻¹ (inv_pos.mpr ht)
    constructor
    · calc
        _ = (4*π/3*(t⁻¹)^3)*t^3 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right lo (by positivity)
    · refine (mul_le_mul_of_nonneg_right hi (show 0 ≤ t^3 by positivity)).trans ?_
      unfold g
      apply le_of_eq
      rw [mul_assoc,← mul_pow,add_mul,inv_mul_cancel₀ ht.ne']
  exact le_antisymm (le_of_tendsto_of_tendsto hf hg (hev.mono fun _ h => h.2))
    (ge_of_tendsto hf (hev.mono fun _ h => h.1))

theorem expansion (hne : X.Nonempty) {r : ℝ} (hr : 0 < r) :
    volume.real (parallel X r) = B.W (coeff X 0) (coeff X 1) (coeff X 2/π) r := by
  rw [polynomial hne hr,cubic hne,B.W]
  field_simp

end Tube

/-- Every nonempty finite set has a parallel volume polynomial with nonnegative coefficients. -/
theorem steiner {X : Finset Space} (hne : X.Nonempty) : Steiner X :=
  ⟨Tube.coeff X 0,Tube.coeff X 1,Tube.coeff X 2/π,
    Tube.coeff_nn ..,Tube.coeff_nn ..,div_nonneg (Tube.coeff_nn ..) pi_pos.le,
    fun _ hr => Tube.expansion hne hr⟩

end Liu.Link
end
end

/-!
## Segment — Diameter tubes and the first intrinsic volume

Slice along the diameter, retain the circular and hemispherical sections and compare quadratic
terms at large radii.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Pointwise Classical RealInnerProductSpace Topology
namespace Liu.Link
open Oler MeasureTheory Real Metric Filter
namespace Tube
open Oler.Edge Oler.Slicing Oler.Rays

theorem cap_integral (r a b z : ℝ) :
    (∫ x in a..b, π*(r^2-(x-z)^2)) =
      π*(r^2*(b-a)-((b-z)^3-(a-z)^3)/3) := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => (x-z)^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_comp_sub_right
      (fun x : ℝ => x^2),integral_pow]
  norm_num [smul_eq_mul,mul_comm]

theorem tube_lower {A : Set Space} {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r)
    (hm : MeasurableSet A) (hf : volume A ≠ ⊤) (hb : Bornology.IsBounded A)
    (ht : ∀ z ∈ Set.Icc (0:ℝ) d, ball (loc (z,0)) r ⊆ A) :
    π*r^2*d+4*π*r^3/3 ≤ volume.real A := by
  obtain ⟨C,hC⟩ := hb.subset_closedBall (0:Space)
  obtain ⟨hi,he⟩ := integrate hm hf
  have hs (x z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) d) :
      π*(r^2-(x-z)^2) ≤ area A x := by
    have sub : slice (ball (loc (z,0)) r) x ⊆ slice A x := fun _ hy => ht z hz hy
    have sub' : slice A x ⊆ closedBall (0:Plane) (√(C^2-(x-0)^2)) := by
      intro y hy
      apply section_closed (0,0) C x
      change loc (x,y) ∈ closedBall (loc (0,0)) C
      rw [loc_zero]
      exact hC hy
    have h := measureReal_mono (μ := volume) sub
      (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono sub'))
    rw [section_ball _ hr,disk] at h
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) pi_pos.le).trans h
  have hleft := intervalIntegral.integral_mono_on (show -r ≤ 0 by linarith)
    ((show Continuous (fun x : ℝ => π*(r^2-(x-0)^2)) by fun_prop).intervalIntegrable _ _)
      hi.intervalIntegrable (fun x _ => hs x 0 ⟨le_rfl,hd⟩)
  have hright := intervalIntegral.integral_mono_on (show d ≤ d+r by linarith)
    ((show Continuous (fun x : ℝ => π*(r^2-(x-d)^2)) by fun_prop).intervalIntegrable _ _)
      hi.intervalIntegrable (fun x _ => hs x d ⟨hd,le_rfl⟩)
  have hmid := intervalIntegral.integral_mono_on hd
    ((continuous_const (y := π*r^2)).intervalIntegrable _ _) hi.intervalIntegrable
    (fun x hx => by simpa using hs x x hx)
  rw [cap_integral] at hleft hright
  rw [intervalIntegral.integral_const,smul_eq_mul] at hmid
  have hu : (∫ x in -r..d+r, area A x) ≤ volume.real A := by
    rw [← he,intervalIntegral.integral_of_le (by linarith : -r ≤ d+r)]
    exact setIntegral_le_integral hi (Eventually.of_forall fun _ => measureReal_nonneg)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := d)
    hi.intervalIntegrable hi.intervalIntegrable,← intervalIntegral.integral_add_adjacent_intervals
    (b := 0) hi.intervalIntegrable hi.intervalIntegrable] at hu
  linarith

theorem axis_smul (x d : ℝ) : x • loc (d,0) = loc (x*d,0) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [loc,Euclid.splitSpace]

variable {X : Finset Space} {p q : Space}

/-- Capsule lower bound for two points, allowing coincidence. -/
theorem segment_bound (hp : p ∈ hull X) (hq : q ∈ hull X) {r : ℝ} (hr : 0 < r) :
    π*r^2*dist p q+4*π*r^3/3 ≤ volume.real (parallel X r) := by
  let d := dist p q
  have hd : 0 ≤ d := dist_nonneg
  let v := loc (d,0)
  let g := (ℝ ∙ (v-(q-p)))ᗮ.reflection
  have hg : g v = q-p := Submodule.reflection_sub
    (show ‖v‖ = ‖q-p‖ by rw [show ‖v‖ = d from axis_norm hd,norm_sub_rev]; exact dist_eq_norm p q)
  let f := fun x => g x + p
  have hf : MeasurePreserving f volume volume :=
    (measurePreserving_add_right volume p).comp g.measurePreserving
  have hc := parallel_compact X r
  have hm := hc.measurableSet
  rw [← hf.measureReal_preimage hm.nullMeasurableSet]
  apply tube_lower hd hr (hf.measurable hm) (by
    rw [hf.measure_preimage hm.nullMeasurableSet]; exact hc.measure_lt_top.ne)
  · obtain ⟨C,hC⟩ := hc.isBounded.subset_closedBall p
    refine (isBounded_iff_subset_closedBall 0).mpr ⟨C,fun x hx => ?_⟩
    have hb := mem_closedBall.mp (hC hx)
    change dist (g x+p) p ≤ C at hb
    simpa [mem_closedBall,dist_eq_norm] using hb
  intro z hz x hx
  have hmem : f (loc (z,0)) ∈ hull X := by
    rcases hd.eq_or_lt with hd'|hd'
    · have hz' : z=0 := by linarith [hz.1,hz.2]
      simpa [f,hz',loc_zero] using hp
    apply (convex_convexHull ℝ (X:Set Space)).segment_subset hp hq
    rw [segment_eq_image']
    refine ⟨z/d,⟨div_nonneg hz.1 hd,(div_le_one hd').mpr hz.2⟩,?_⟩
    unfold f
    change p + (z/d) • (q-p) = _
    rw [← hg,← g.map_smul,show (z/d) • v = loc (z,0) by
      unfold v; rw [axis_smul,div_mul_cancel₀ _ hd'.ne'],add_comm]
  apply ball_in_parallel hmem r
  have h := (mem_ball.mp hx).le
  change dist (g x+p) (g _+p) ≤ r
  rw [dist_add_right,dist_eq_norm,← map_sub,g.norm_map,← dist_eq_norm]
  exact h

theorem width (hne : X.Nonempty) (hp : p ∈ hull X) (hq : q ∈ hull X) :
    π*dist p q ≤ coeff X 2 := by
  let f (t : ℝ) := coeff X 0*t^2+coeff X 1*t+coeff X 2
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (coeff X 2)) := by
    have ht : Continuous f := by unfold f; fun_prop
    simpa [f] using (ht.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))).tendsto
  refine ge_of_tendsto hf ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have h := segment_bound hp hq (inv_pos.mpr ht)
  rw [polynomial hne (inv_pos.mpr ht),cubic hne] at h
  field_simp at h
  unfold f
  apply le_of_mul_le_mul_right _ ht
  linarith

end Tube

theorem long_segment {X : Finset Space} {p q : Space}
    (hp : p ∈ Tube.hull X) (hq : q ∈ Tube.hull X) (h : (X.card:ℝ)-1 ≤ dist p q)
    {r : ℝ} (hr : 0 < r) : B.chain X.card r ≤ volume.real (parallel X r) := by
  apply le_trans _ (Tube.segment_bound hp hq hr)
  unfold B.chain
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ π*r^2 by positivity)]

end Liu.Link
end
end

/-!
## Growth — Thickening deep sites and bounding diameter in Section 12.1

Compare the Steiner polynomials at t and 2t as t tends to zero.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise Topology
namespace Liu.Link
open Oler MeasureTheory Real Metric Finset Filter

variable {X : Finset Space}

def mass (X : Finset Space) (r : ℝ) := B.rho * volume.real (parallel X r)

/-- Brunn–Minkowski for a parallel body and a ball. -/
def BrunnBall : Prop :=
  ∀ (K : Set Space), IsCompact K → Convex ℝ K → K.Nonempty →
    ∀ (s x y : ℝ), 0 ≤ s → 0 ≤ x → 0 ≤ y →
    x^3 ≤ B.rho * volume.real K → y^3 ≤ B.rho * volume.real (closedBall (0:Space) s) →
    (x+y)^3 ≤ B.rho * volume.real (K + closedBall 0 s)

theorem grow (bm : BrunnBall) (hne : X.Nonempty) {r s x : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hx : 0 ≤ x) (h : x^3 ≤ mass X r) :
    (x+1.809*s)^3 ≤ mass X (r+s) := by
  obtain ⟨p,hp⟩ := hne
  have hk : (parallel X r).Nonempty :=
    ⟨p,ball_in_parallel (subset_convexHull ℝ _ hp) r (mem_closedBall_self hr)⟩
  have hb : (1.809*s)^3 ≤ B.rho*volume.real (closedBall (0:Space) s) := by
    rw [ball_volume _ hs,mul_pow]
    linarith [mul_le_mul_of_nonneg_right B.density_bounds.1.le (show 0 ≤ s^3 by positivity),
      show 0 ≤ s^3 by positivity]
  have he := bm (parallel X r) (parallel_compact _ _)
    ((convex_convexHull _ _).add (convex_closedBall _ _)) hk s x _ hs hx (by positivity) h hb
  rw [parallel,add_assoc,closedBall_add_closedBall hr hs,zero_add] at he
  exact he

theorem small_card (hx : UnitSet X) (hne : X.Nonempty) (hc : X.card ≤ 2)
    {r : ℝ} (hr : 0 < r) : B.chain X.card r ≤ volume.real (parallel X r) := by
  by_cases h : 1 < X.card
  · obtain ⟨p,hp,q,hq,hne'⟩ := one_lt_card.mp h
    refine long_segment (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq) ?_ hr
    have hd : 1 ≤ dist p q := by
      rw [dist_eq_norm,← sq_le_sq₀ zero_le_one (norm_nonneg _),one_pow]
      exact hx hp hq hne'
    rw [show X.card = 2 by omega]
    norm_num
    exact hd
  obtain ⟨p,hp⟩ := hne
  refine long_segment (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hp) ?_ hr
  have hh : (X.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt h
  rw [dist_self]
  linarith

def core (X : Finset Space) := (deep X).image (site X)

theorem core_card (X : Finset Space) : (core X).card = (deep X).card :=
  card_image_of_injective _ (fun _ _ h => X.equivFin.symm.injective (Subtype.ext h))

theorem core_unit (hx : UnitSet X) : UnitSet (core X) := by
  have sub : core X ⊆ X := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact site_mem i
  exact fun _ hp _ hq => hx (sub hp) (sub hq)

theorem core_sub (h : DeepBalls X) : parallel (core X) (1/2) ⊆ Tube.hull X := by
  have hsub : (core X : Set Space) + closedBall 0 (1/2) ⊆ Tube.hull X := by
    apply Set.add_subset_iff.mpr
    intro p hp z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    apply h i hi
    simpa [mem_closedBall,dist_eq_norm] using hz
  have g := convexHull_min hsub (convex_convexHull ℝ (X:Set Space))
  rw [convexHull_add,(convex_closedBall (0:Space) (1/2)).convexHull_eq] at g
  exact g

theorem core_thickening (h : DeepBalls X) {t : ℝ} (ht : 0 ≤ t) :
    mass (core X) (1/2+t) ≤ mass X t := by
  apply mul_le_mul_of_nonneg_left _ B.rho_pos.le
  apply measureReal_mono _ (parallel_compact _ _).measure_lt_top.ne
  have he : closedBall (0:Space) (1/2+t) =
      closedBall (0:Space) (1/2) + closedBall 0 t := by
    rw [closedBall_add_closedBall (by norm_num) ht,zero_add]
  rw [parallel,he,← add_assoc]
  exact Set.add_subset_add_right (core_sub h)

/-- The strict relaxation of (12.1) is used on the deep subset. -/
def Critical (X : Finset Space) : Prop := (X.card:ℝ) - 0.368 ≤ mass X B.rStar

theorem core_lower (bm : BrunnBall) (h : DeepBalls X) (hd : (deep X).Nonempty)
    (hk : Critical (core X)) {t : ℝ} (ht : 0 ≤ t) :
    (B.w (deep X).card+1.809*(1/2+t-B.rStar))^3 ≤ mass X t := by
  have hn : (1:ℝ) ≤ (deep X).card := by exact_mod_cast card_pos.mpr hd
  obtain ⟨hw,hwe⟩ := B.cubeRoot_spec (show 0 ≤ ((deep X).card:ℝ)-0.368 by linarith)
  have hc : (core X).Nonempty := image_nonempty.mpr hd
  have hg := grow bm hc (show 0 ≤ B.rStar by linarith [B.rStar_bounds.1])
    (show 0 ≤ 1/2+t-B.rStar by linarith [B.rStar_bounds.2]) hw
    (by rw [hwe,← core_card]; exact hk)
  rw [show B.rStar+(1/2+t-B.rStar)=1/2+t by ring] at hg
  exact hg.trans (core_thickening h ht)

variable {a : ℝ}
theorem admissible_bound (bm : BrunnBall) (h : DeepBalls X) (hd : (deep X).Nonempty)
    (hk : Critical (core X)) (ha : B.rStar ≤ a) (hbad : mass X a < X.card) :
    (B.w (deep X).card+0.904)^3 < (X.card:ℝ) := by
  have hw : 0 ≤ B.w (deep X).card := by
    have hn : (1:ℝ) ≤ (deep X).card := by exact_mod_cast card_pos.mpr hd
    exact (B.cubeRoot_spec (by linarith)).1
  have hi := core_lower bm h hd hk (show 0 ≤ a by linarith [B.rStar_bounds.1])
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (by linarith) 3) (hi.trans_lt hbad)

namespace Tube

theorem reserves (bm : BrunnBall) (hne : X.Nonempty) {v : ℝ} (hv : 0 ≤ v)
    (low : ∀ t : ℝ, 0 < t → v^3 ≤ mass X t) :
    v^3 ≤ B.rho*coeff X 0 ∧ 3*1.809*v^2 ≤ B.rho*coeff X 1 := by
  let P := fun t => B.rho*(coeff X 0+t*coeff X 1+t^2*coeff X 2+t^3*coeff X 3)
  let D := fun t => B.rho*(coeff X 1+3*t*coeff X 2+7*t^2*coeff X 3)
  have p (t : ℝ) (ht : 0 < t) : mass X t = P t := by rw [mass,polynomial hne ht]
  have hp : Tendsto P (𝓝[>] 0) (𝓝 (B.rho*coeff X 0)) := by
    have ht : Continuous P := by unfold P; fun_prop
    simpa [P] using (ht.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))).tendsto
  have hd : Tendsto D (𝓝[>] 0) (𝓝 (B.rho*coeff X 1)) := by
    have ht : Continuous D := by unfold D; fun_prop
    simpa [D] using (ht.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))).tendsto
  constructor
  · apply ge_of_tendsto hp
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (low t ht).trans_eq (p t ht)
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  obtain ⟨hw,hwe⟩ := B.cubeRoot_spec (show 0 ≤ mass X t from (by positivity : 0 ≤ v^3).trans (low t ht))
  have hvw : v ≤ B.cubeRoot (mass X t) := by
    apply (pow_le_pow_iff_left₀ hv hw (by decide : 3 ≠ 0)).mp
    rw [hwe]; exact low t ht
  have hu := grow bm hne ht.le ht.le hw hwe.le
  have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hvw 2) ht.le
  have nn := mul_nonneg hw (sq_nonneg t)
  have c : 0 ≤ t^3 := by positivity
  apply le_of_mul_le_mul_right _ ht
  rw [p _ (add_pos ht ht)] at hu
  have he := hwe.trans (p t ht)
  unfold D
  unfold P at hu he
  linarith only [hi,hu,he,nn,c]

end Tube

/-- The strict upper bound (12.3) holds for every pair of points. -/
theorem diameter_bound (bm : BrunnBall) (hne : X.Nonempty) (h : DeepBalls X)
    (hd : (deep X).Nonempty) (hk : Critical (core X)) (ha : B.rStar ≤ a)
    (hbad : mass X a < X.card) {p q : Space} (hp : p ∈ Tube.hull X) (hq : q ∈ Tube.hull X) :
    dist p q < B.diameterBound X.card (B.w (deep X).card) := by
  let v := B.w (deep X).card + 0.045
  have hn : (1:ℝ) ≤ (deep X).card := by exact_mod_cast card_pos.mpr hd
  have hw : 0 ≤ B.w (deep X).card := (B.cubeRoot_spec (by linarith)).1
  have hv : 0 ≤ v := by unfold v; positivity
  have ha' : 0 < a := by linarith [B.rStar_bounds.1]
  have low (t : ℝ) (ht : 0 < t) : v^3 ≤ mass X t := by
    refine le_trans (pow_le_pow_left₀ hv ?_ 3) (core_lower bm h hd hk ht.le)
    unfold v
    linarith [B.rStar_bounds.2]
  obtain ⟨h₀,h₁⟩ := Tube.reserves bm hne hv low
  have h₂ := Tube.width hne hp hq
  have hπ : 1 ≤ B.rho*π*a^2 := by
    rw [← B.critical_scale]
    have hp := B.rho_pos
    have hr : 0 < B.rStar := by linarith [B.rStar_bounds.1]
    gcongr
  have hi := mul_le_mul_of_nonneg_right h₁ ha'.le
  have hi' := mul_le_mul_of_nonneg_right (show 2.57 ≤ 3*1.809*a by
    linarith [B.rStar_bounds.1]) (sq_nonneg v)
  have ht := mul_le_mul_of_nonneg_left h₂ (mul_nonneg B.rho_pos.le (sq_nonneg a))
  have hu := mul_le_mul_of_nonneg_right hπ (dist_nonneg (x := p) (y := q))
  have hl := mul_le_mul_of_nonneg_right hπ ha'.le
  rw [mass,Tube.polynomial hne ha',Tube.cubic hne] at hbad
  change dist p q < (X.card:ℝ)-v^3-2.57*v^2-0.63
  linarith only [hbad,h₀,hi,hi',ht,hu,hl,ha,B.rStar_bounds.1]

end Liu.Link
end
end

/-!
## Endpoint — Allocation and exterior angles in (7.2)

The cubic term partitions the normal cones without a general-position assumption. Critical cells
are scored by cluster.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace Liu.Link
open Oler Oler.Local MeasureTheory Real Finset
variable {X : Finset Space} {r : ℝ}

namespace Tube

theorem singleton_degree (p : Space) : degree {p} = 3 := by
  have hp : plane {p} = ⊥ := by
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    simp [hull] at hx hy
    simp [hx,hy]
  have he := (plane {p}).finrank_add_finrank_orthogonal
  have h0 : Module.finrank ℝ (plane {p}) = 0 := by rw [hp]; simp
  rw [h0,zero_add] at he
  exact he.trans finrank_euclideanSpace_fin

theorem singles (X : Finset Space) :
    (labels X).filter (fun A => degree A = 3) = X.image (fun p => {p}) := by
  ext A
  constructor
  · intro h
    obtain ⟨ha,hd⟩ := mem_filter.mp h
    obtain ⟨hs,p,hp⟩ := info ha
    have hz : plane A = ⊥ := ((plane A).orthogonal_eq_top_iff).mp
      (Submodule.eq_top_of_finrank_eq (hd.trans finrank_euclideanSpace_fin.symm))
    refine mem_image.mpr ⟨p,hs hp,?_⟩
    ext q
    rw [mem_singleton]
    refine ⟨fun e => e.symm ▸ hp,fun hq => ?_⟩
    have h : q-p ∈ plane A := Submodule.subset_span
      ⟨q,subset_convexHull ℝ _ hq,p,subset_convexHull ℝ _ hp,rfl⟩
    simpa [hz,sub_eq_zero] using h
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨by simp [labels,hp],singleton_degree p⟩

end Tube

def exterior (X : Finset Space) (i : Fin X.card) :=
  volume.real (Tube.piece X 1 {site X i}) / (4*π/3)

theorem site_sum (X : Finset Space) (f : Space → ℝ) :
    (∑ i, f (site X i)) = ∑ p ∈ X, f p :=
  (Fintype.sum_equiv X.equivFin.symm (fun i => f (site X i))
    (fun q : ↥X => f q.val) (fun _ => rfl)).trans (sum_coe_sort X f)

theorem exterior_nn (X : Finset Space) (i : Fin X.card) : 0 ≤ exterior X i :=
  div_nonneg measureReal_nonneg (by positivity)

theorem exterior_sum (hne : X.Nonempty) : ∑ i, exterior X i = 1 := by
  have h := Tube.cubic hne
  rw [Tube.coeff,← sum_filter,Tube.singles,sum_image] at h
  · unfold exterior
    rw [← sum_div,site_sum X (fun p => volume.real (Tube.piece X 1 {p})),h,div_self (by positivity)]
  · intro x _ y _ h
    simpa using h

variable {n : ℕ}

/-- Pass only endpoint contributions to individual sites and keep critical cells together. -/
def available (m : Mesh X n) (r : ℝ) (c : Fin n) :=
  (if (m.crit c).Nonempty then 0 else m.gamma c) -
    rho*(volume.real (m.bulk.body c)-m.bulk.part c (parallel X r))

theorem cluster_identity (m : Mesh X n) :
    (∑ c, if (m.crit c).Nonempty then m.gamma c else 0) = ∑ E ∈ m.edges, m.cluster E := by
  have h := Balance.sum_share m.incidence m.gamma (fun _ => -1)
  rw [← show (∑ E ∈ m.incidence.edges, Balance.share m.incidence m.gamma (fun _ => -1) E) =
      ∑ E ∈ m.edges, m.cluster E from by
        refine sum_congr rfl fun E _ => ?_
        unfold Mesh.cluster Balance.share Balance.cluster
        simp only [mul_neg_one,sub_neg_eq_add]
        rfl]
  exact h.symm

theorem available_budget (m : Mesh X n) (hl : m.Laws) (r : ℝ) :
    (∑ c, available m r c) + rho*(volume.real (covered X)-volume.real (parallel X r)) ≤
      ∑ c, m.gamma c := by
  have hnon := sum_nonneg hl.edges
  rw [← cluster_identity m] at hnon
  have he : (∑ c, if (m.crit c).Nonempty then 0 else m.gamma c) +
      (∑ c, if (m.crit c).Nonempty then m.gamma c else 0) = (∑ c, m.gamma c) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by split <;> simp)
  have ht := m.bulk.additivity MeasurableSet.univ
  simp only [Pieces.part,part_total,Set.univ_inter] at ht
  have hv := measureReal_mono (μ := volume) (Set.inter_subset_left
    (s := parallel X r) (t := covered X)) (parallel_compact X r).measure_lt_top.ne
  simp only [available,sum_sub_distrib,← mul_sum,m.bulk.additivity
    (parallel_compact X r).measurableSet,ht]
  linarith only [he,hnon,mul_le_mul_of_nonneg_left hv (show 0 ≤ rho from B.rho_pos.le)]

def factorR (r : ℝ) := B.rho * π * r^2
def delta (r : ℝ) := 1-4*r/3

structure Allocation (m : Mesh X n) (r : ℝ) where
  share : Fin n → Fin X.card → ℝ
  local_bound : ∀ c, ∑ i, share c i ≤ available m r c

namespace Allocation
variable {m : Mesh X n} (d : Allocation m r)

def score (i : Fin X.card) : ℝ :=
  b*kappa X (site X i) - B.excess r + (∑ c, d.share c i) + factorR r * delta r * exterior X i

theorem bound (hl : m.Laws) (hne : X.Nonempty) :
    (∑ i, d.score i) ≤ mass X r - factorR r * ((X.card:ℝ) - delta r) := by
  have hb := available_budget m hl r
  have hs := sum_le_sum (s := univ) (fun c _ => d.local_bound c)
  have he := scalar m
  rw [normalization.1,normalization.2.2.1] at he
  have hc : (∑ i, ∑ c, d.share c i) = ∑ c, ∑ i, d.share c i := sum_comm
  simp only [score,sum_add_distrib,sum_sub_distrib,← mul_sum,exterior_sum hne,
    hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,site_sum X (kappa X)]
  unfold mass factorR B.excess
  rw [normalization.1]
  linarith only [he,hb,hs]

theorem threshold (hl : m.Laws) (hne : X.Nonempty) (ha : B.Threshold X.card r) :
    ∑ i, d.score i ≤ mass X r - X.card := by
  have he : factorR r * ((X.card:ℝ)-delta r) = X.card := by
    unfold factorR delta
    have hg := ha.2
    unfold B.chain at hg
    linarith only [hg]
  simpa only [he] using d.bound hl hne

end Allocation

theorem critical_lower (hne : X.Nonempty) {m : Mesh X n} (hl : m.Laws)
    (d : Allocation m B.rStar) (h : ∀ i, 0 ≤ d.score i) :
    (X.card:ℝ) - (1 - 4*B.rStar/3) ≤ mass X B.rStar ∧ Critical X := by
  have hu := (sum_nonneg (s := univ) (fun i _ => h i)).trans (d.bound hl hne)
  rw [factorR,B.critical_scale,delta] at hu
  unfold Critical
  constructor <;> linarith [B.rStar_bounds.1]

end Liu.Link
end
end
