module

public import Packing.VerifiedResults

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical RealInnerProductSpace

/-! ## NorthHeight — Missing directions and the north polar region for short cliques of size at most three -/
namespace Liu.Link.Triangle
open Oler Oler.Rays Graph HullGraph MeasureTheory Real Finset Metric Flux
variable {X T F : Finset Space} {p u x : Space} {f : Space → ℝ}

/-- Closed cones over single sites, short edges and short-edge triangles. -/
def screen (p : Space) (T : Finset Space) : Set Space :=
  {x | ∃ F ⊆ T, F.card ≤ 3 ∧
    (∀ i ∈ F, ∀ j ∈ F, i ≠ j → adjacent (ray p i) (ray p j)) ∧
    ∃ f : Space → ℝ, (∀ i ∈ F, 0 ≤ f i) ∧ ∑ i ∈ F, f i • ray p i = x}

theorem gram_sum (ht : F ⊆ weighted X p)
    (ha : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → adjacent (ray p i) (ray p j))
    (hf : ∀ i ∈ F, 0 ≤ f i) (he : ∑ i ∈ F, f i • ray p i = x) :
    0.374*(∑ i ∈ F, f i)^2 + 0.626*(∑ i ∈ F, f i ^ 2) ≤ ‖x‖^2 := by
  have step (i) (hi : i ∈ F) :
      0.374*(∑ j ∈ F, f j) + 0.626*f i ≤ ⟪ray p i,x⟫ := by
    rw [← he,inner_sum,mul_sum]
    have hh : ∑ j ∈ F, (if i = j then 0.626*f i else 0) = 0.626*f i := by simp [hi]
    rw [← hh,← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [real_inner_smul_right]
    split
    next h =>
      rw [← h,real_inner_self_eq_norm_sq,ray_unit (ht hi)]
      linarith
    next h =>
      linarith only [mul_le_mul_of_nonneg_left (cos68.le.trans (ha i hi j hj h)) (hf j hj)]
  have hh := sum_le_sum (s := F) (fun i hi => mul_le_mul_of_nonneg_left (step i hi) (hf i hi))
  have h : (∑ i ∈ F, f i * ⟪ray p i,x⟫) = ‖x‖^2 := by
    simpa only [sum_inner,real_inner_smul_left,real_inner_self_eq_norm_sq] using
      congrArg (fun z => ⟪z,x⟫) he
  rw [h] at hh
  refine le_trans (le_of_eq ?_) hh
  simp_rw [mul_add,sum_add_distrib,← sum_mul,show ∀ z : ℝ, z * (0.626*z) = 0.626*z^2 by intro z;ring,← mul_sum]
  ring

theorem proj_sum (ht : F ⊆ weighted X p)
    (hu : projection (neighbours X p) u < 0.065) (hf : ∀ i ∈ F, 0 ≤ f i)
    (he : ∑ i ∈ F, f i • ray p i = x) : ⟪u,x⟫ ≤ 0.065*(∑ i ∈ F, f i) := by
  rw [← he,inner_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hv : ray p i ∈ insert (0:Space) (neighbours X p) :=
    mem_insert_of_mem (mem_image.mpr ⟨i,(mem_filter.mp (ht hi)).1,rfl⟩)
  rw [real_inner_smul_right,mul_comm (0.065:ℝ)]
  exact mul_le_mul_of_nonneg_left ((le_sup' (fun v => ⟪u,v⟫) hv).trans hu.le) (hf i hi)

theorem ray_height (ht : F ⊆ weighted X p) (hu : projection (neighbours X p) u < 0.065)
    (ha : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → adjacent (ray p i) (ray p j))
    (hf : ∀ i ∈ F, 0 ≤ f i) (he : ∑ i ∈ F, f i • ray p i = x) :
    (F.card ≤ 3 → ⟪u,x⟫ ≤ 0.086*‖x‖) ∧ (F.card ≤ 2 → ⟪u,x⟫ ≤ 0.08*‖x‖) := by
  have h := gram_sum ht ha hf he
  have hp := proj_sum ht hu hf he
  have hc := sum_mul_sq_le_sq_mul_sq F f (fun _ => 1)
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at hc
  have hb (n : ℕ) (hn : F.card ≤ n) :
      (∑ i ∈ F, f i)^2 ≤ (n:ℝ) * ∑ i ∈ F, f i^2 :=
    hc.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
  constructor <;> intro hk <;> refine hp.trans (le_of_sq_le_sq ?_ (by positivity)) <;>
    have hc' := hb _ hk <;> norm_num at hc' <;> rw [mul_pow,mul_pow] <;>
    linarith only [h,hc',sq_nonneg ‖x‖]

theorem screen_low (ht : T ⊆ weighted X p) (hu : projection (neighbours X p) u < 0.065) :
    closure (screen p T) ⊆ {x | ⟪u,x⟫ ≤ 0.086*‖x‖} := by
  apply closure_minimal _ (isClosed_le (by fun_prop) (by fun_prop))
  rintro x ⟨F,hF,hc,ha,f,hf,he⟩
  exact (ray_height (hF.trans ht) hu ha hf he).1 hc

theorem union_subset_screen (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (D : Diagram p T) : union D ⊆ screen p T := by
  intro x h
  obtain ⟨F,hF,hx'⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨hF,hc,hb⟩ := mem_filter.mp hF
  have hs := (D.face_info hF).1
  obtain ⟨f,hf⟩ := represent hx hp ht hs hx'
  refine ⟨F,hs,hc.le,?_,f,fun i _ => hf.nn i,?_⟩
  · intro i hi j hj hn
    exact (mem_filter.mp (full_adjacent (N := linked p T) (fun i hi h => D.ne _ (hs hi) _ h rfl)
        hc hb hi hj hn)).2
  rw [sum_subset hs (fun i _ hi => by simp [hf.off i hi]),hf.sum]

end Liu.Link.Triangle

/-! ## NorthRegion — A cap in the north component and its area via truncated radial volume -/
namespace Liu.Link.Triangle
open Oler Oler.Rays Graph HullGraph MeasureTheory Real Finset Metric Flux
variable {X T F : Finset Space} {p u x : Space}

def north (p : Space) (T : Finset Space) (u : Space) : Set Space :=
  connectedComponentIn (ball (0:Space) 1 \ closure (screen p T)) ((0.5:ℝ) • u)

theorem north_open (p : Space) (T : Finset Space) (u : Space) : IsOpen (north p T u) :=
  (isOpen_ball.sdiff isClosed_closure).connectedComponentIn

theorem north_in (p : Space) (T : Finset Space) (u : Space) :
    north p T u ⊆ ball (0:Space) 1 \ closure (screen p T) :=
  connectedComponentIn_subset ..

def crown (u : Space) := ball (0:Space) 1 ∩ {x | 0.086*‖x‖ < ⟪u,x⟫}

theorem crown_convex (u : Space) : Convex ℝ (crown u) := by
  refine (convex_ball ..).inter ?_
  intro x hx y hy a b ha hb he
  change 0.086*‖x‖ < ⟪u,x⟫ at hx
  change 0.086*‖y‖ < ⟪u,y⟫ at hy
  change 0.086*‖a • x + b • y‖ < ⟪u,a • x + b • y⟫
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hn := norm_add_le (a • x) (b • y)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] at hn
  rcases ha.eq_or_lt with h|h
  · subst a
    norm_num at he
    rw [he] at hn ⊢
    linarith
  linarith only [hn,mul_lt_mul_of_pos_left hx h,mul_le_mul_of_nonneg_left hy.le hb]

theorem crown_subset (ht : T ⊆ weighted X p) (hn : ‖u‖ = 1)
    (hu : projection (neighbours X p) u < 0.065) : crown u ⊆ north p T u := by
  refine (crown_convex u).isPreconnected.subset_connectedComponentIn ?_ ?_
  · constructor
    · rw [mem_ball,dist_zero_right,norm_smul,hn]; norm_num
    change 0.086*‖(0.5:ℝ) • u‖ < ⟪u,(0.5:ℝ) • u⟫
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,hn]; norm_num
  exact fun x h => ⟨h.1,fun h' => (show 0.086*‖x‖ < ⟪u,x⟫ from h.2).not_ge (screen_low ht hu h')⟩

theorem north_lower (ht : T ⊆ weighted X p) (hn : ‖u‖ = 1)
    (hu : projection (neighbours X p) u < 0.065) :
    2*π*(1-0.09) ≤ 3*volume.real (north p T u) := by
  have hh : wedge u 0.09 \ {(0:Space)} ⊆ north p T u := by
    intro x hx
    apply crown_subset ht hn hu
    have hp := norm_pos_iff.mpr (show x ≠ 0 from hx.2)
    have hb : 0.09*‖x‖*‖u‖ ≤ ⟪x,u⟫ := hx.1.2
    rw [hn,real_inner_comm] at hb
    exact ⟨hx.1.1,by change 0.086*‖x‖ < ⟪u,x⟫; linarith⟩
  have he : wedge u 0.09 \ {(0:Space)} =ᵐ[volume] wedge u 0.09 := by
    have hz : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff];simp
    filter_upwards [hz] with x hx
    simp [hx]
  have hh' := measureReal_mono (μ := volume) hh (measure_ne_top_of_subset
    (Set.Subset.trans (north_in ..) Set.sdiff_subset) measure_ball_lt_top.ne)
  rw [measureReal_congr he,cone_volume (by rw [hn]; norm_num) (by norm_num) (by norm_num)] at hh'
  linarith

theorem north_complement (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (D : Diagram p T) (u : Space) : union D ⊆ ball (0:Space) 1 \ north p T u := by
  intro x h
  obtain ⟨_,_,hx'⟩ := Set.mem_iUnion₂.mp h
  exact ⟨hx'.2,fun hn => (north_in _ _ _ hn).2 (subset_closure (union_subset_screen hx hp ht D h))⟩

theorem exterior_area (p : Space) (T : Finset Space) (u : Space) :
    3*volume.real (ball (0:Space) 1 \ north p T u) = 4*π - 3*volume.real (north p T u) := by
  rw [measureReal_sdiff (Set.Subset.trans (north_in ..) Set.sdiff_subset)
    (north_open ..).measurableSet measure_ball_lt_top.ne]
  have h := Oler.Edge.full_ball
  rw [volume.addHaar_real_closedBall 0 zero_le_one,one_pow,one_mul] at h
  linarith

end Liu.Link.Triangle

/-! ## NorthIsoperimetry — North face area and perimeter from a graph boundary bound and spherical polygon isoperimetry -/
namespace Liu.Link.Triangle
open Oler Oler.Local Oler.Rays Graph HullGraph MeasureTheory Real Finset Metric Flux
variable {X T : Finset Space} {p u : Space} {A : ℝ}

/-- Only the radial boundary inside the unit ball counts, excluding the origin and the outer sphere. -/
def Rim (U : Set Space) (E : Finset (Space × Space)) : Prop :=
  ∀ x ∈ frontier U, x ∈ ball (0:Space) 1 → x ≠ 0 →
    ∃ e ∈ E, direction x ∈ arc e.1 e.2

def cost (E : Finset (Space × Space)) :=
  ∑ e ∈ E, arccos ⟪e.1,e.2⟫

def ShortRim (U : Set Space) : Prop :=
  ∃ E : Finset (Space × Space), E.card ≤ 5 ∧ Rim U E ∧
    ∀ e ∈ E, ‖e.1‖ = 1 ∧ ‖e.2‖ = 1 ∧ adjacent e.1 e.2

/-- Finite-arc spherical isoperimetry allowing repeated lengths. -/
def ArcIso : Prop :=
  ∀ U : Set Space, IsOpen U → IsConnected U → U ⊆ ball (0:Space) 1 →
    ∀ E : Finset (Space × Space), Rim U E →
      (∀ e ∈ E, ‖e.1‖ = 1 ∧ ‖e.2‖ = 1 ∧ adjacent e.1 e.2) →
      (3*volume.real U)*(4*π-3*volume.real U) ≤ (cost E)^2

theorem cost_sq {E : Finset (Space × Space)} (hc : E.card ≤ 5)
    (he : ∀ e ∈ E, ‖e.1‖ = 1 ∧ ‖e.2‖ = 1 ∧ adjacent e.1 e.2) :
    (cost E)^2 ≤ (10*theta)^2 := by
  have ht : 0 ≤ theta := by unfold theta;positivity
  have hs : cost E ≤ ∑ _ ∈ E, 2*theta := by
    refine sum_le_sum fun e h => ?_
    exact (arccos_le_arccos (he e h).2.2).trans_eq
      (arccos_cos (by positivity) (by unfold theta;linarith [pi_pos]))
  rw [sum_const,nsmul_eq_mul] at hs
  have hd : (E.card:ℝ) ≤ 5 := by exact_mod_cast hc
  have hu : cost E ≤ 10*theta := by nlinarith
  exact pow_le_pow_left₀ (sum_nonneg fun e _ => arccos_nonneg _) hu 2

theorem smaller_side (hl : 2*π*(1-0.09) ≤ A)
    (hi : A*(4*π-A) ≤ (10*theta)^2) : 4*π-A ≤ 4.22 := by
  have hh : (10*theta)^2 < 4.22*(4*π-4.22) := by
    have h : π^2 ≤ 3.141593^2 := pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2
    unfold theta
    linarith only [h,pi_gt_d6]
  by_contra! h
  linarith only [mul_pos (sub_pos.mpr h) (show 0 < A-4.22 by linarith [pi_gt_three]),hi,hh]

theorem cover_of_rim (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hn : ‖u‖ = 1) (hu : projection (neighbours X p) u < 0.065)
    (hi : ArcIso) (h : ShortRim (north p T u)) (D : Diagram p T) :
    ∃ B : Set Space, volume B ≠ ⊤ ∧ union D ⊆ B ∧ 3*volume.real B ≤ 4.22 := by
  obtain ⟨E,hc,hr,he⟩ := h
  have hl := north_lower ht hn hu
  have hc' : IsConnected (north p T u) := by
    refine ⟨Set.ne_empty_iff_nonempty.mp ?_,isPreconnected_connectedComponentIn⟩
    intro he'
    rw [he',measureReal_empty] at hl
    linarith [pi_pos]
  have hb := hi _ (north_open ..) hc' ((north_in ..).trans Set.sdiff_subset) E hr he
  refine ⟨_,measure_ne_top_of_subset Set.sdiff_subset measure_ball_lt_top.ne,
    north_complement hx hp ht D u,?_⟩
  rw [exterior_area]
  exact smaller_side hl (hb.trans (cost_sq hc he))

/-- The remaining boundary condition asks for a cover by at most five short arcs. -/
def FiveArcs : Prop :=
  ∀ (X : Finset Space), UnitSet X → 8 ≤ X.card →
    ∀ i ∉ deep X, let p := site X i
                  let T := weighted X p
                  7 < 12-kappa X p → 12-kappa X p ≤ 11 →
                  (pieces (neighbours X p) (π/4)).card = 1 →
                  (T.card = 9 ∨ T.card = 10) → (T.card:ℝ)-0.6 ≤ 12-kappa X p →
                  2*(3*(T.card:ℝ)-9) < totalDegree p T →
                  ∀ u ∈ unit, projection (neighbours X p) u < 0.065 → ShortRim (north p T u)

theorem criterion (hi : ArcIso) (hr : FiveArcs) : NorthCriterion := by
  intro X hx hn i hi' hl hh hc hk hm he hg D _
  obtain ⟨u,hu,ht⟩ := he
  exact cover_of_rim hx (site_mem i) (Finset.Subset.refl _) (unit_norm hu) ht hi
    (hr X hx hn i hi' hl hh hc hk hm hg u hu ht) D

end Liu.Link.Triangle

namespace Liu.Link
open Oler MeasureTheory Triangle

theorem Results.rim (H : Results) (v : Layers.ParallelLaw) (f : CriticalFlux)
    (hi : ArcIso) (h : FiveArcs) {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/Real.sqrt 2 < volume.real (parallel X r) :=
  H.boundary v f (criterion hi h) hx hne hr

end Liu.Link
