module

public import Packing.Insertion

/-! ## Gain — Radial gain from interior depth by contracting a ball inside the hull -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise Topology RealInnerProductSpace
namespace Liu.Link.Flux
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

variable {r d t L : ℝ} {p u v : Space} {X : Finset Space}

def enhanced (r t d : ℝ) := min R ((r+d)/(√(1-t^2)+t*d))

theorem root_bounds (ht : 0 ≤ t) (ht' : t ≤ R) :
    R ≤ √(1-t^2) ∧ √(1-t^2) ≤ 1 ∧ √(1-t^2)^2 = 1-t^2 := by
  have he := sq_sqrt (show 0 ≤ 1-t^2 by nlinarith [R_sq])
  exact ⟨le_sqrt_of_sq_le (by nlinarith [R_sq]),by nlinarith,he⟩

/-- Contract the ball centered at p to a ball centered at p+s v with radius (1−s)d. -/
theorem move_ball (h : closedBall p d ⊆ Tube.hull X) (hv : p+v ∈ Tube.hull X)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    closedBall (p+s • v) ((1-s)*d) ⊆ Tube.hull X := by
  intro x hx
  let y := (1-s)⁻¹ • (x-(p+s • v))
  have ha : 0 < 1-s := by linarith
  have hy : p+y ∈ Tube.hull X := by
    apply h
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ ha,← dist_eq_norm]
    exact hx
  have he := (convex_convexHull ℝ (X:Set Space)) hy hv ha.le hs (sub_add_cancel 1 s)
  rw [smul_add,show (1-s) • y = x-(p+s • v) from smul_inv_smul₀ ha.ne' _] at he
  convert he using 1
  module

theorem enhanced_ray (h : closedBall p d ⊆ Tube.hull X) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ R) (hn : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hv' : p+v ∈ Tube.hull X) (hdot : t ≤ ⟪u,v⟫)
    (hL : 0 ≤ L) (hL' : L ≤ enhanced r t d) : p + L • u ∈ parallel X r := by
  obtain ⟨hw,_,he⟩ := root_bounds ht ht'
  obtain ⟨hl,hu⟩ := le_min_iff.mp hL'
  have hp := Power.Rpos.trans_le hw
  have hs : L*t < 1 := (mul_le_mul hl ht' ht Power.Rpos.le).trans_lt (by nlinarith [R_sq])
  have hball := move_ball h hv' (mul_nonneg hL ht) hs
  have hh : closedBall (p+(L*t) • v) ((1-L*t)*d+r) ⊆ parallel X r := by
    have h₀ := closedBall_add_closedBall (mul_nonneg (sub_nonneg.mpr hs.le) hd) hr
      (p+(L*t) • v) (0:Space)
    rw [add_zero] at h₀
    rw [← h₀]
    exact Set.add_subset_add_right hball
  apply hh
  have he' := (le_div_iff₀ (add_pos_of_pos_of_nonneg hp (mul_nonneg ht hd))).mp hu
  rw [mem_closedBall,dist_eq_norm,add_sub_add_left_eq_sub]
  refine le_trans ?_ (show L*√(1-t^2) ≤ (1-L*t)*d+r by linarith only [he'])
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real,norm_smul,norm_smul,hn,hv,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hL,abs_of_nonneg (mul_nonneg hL ht),real_inner_smul_left,real_inner_smul_right,
    mul_pow L (√(1-t^2)),he]
  linarith only [mul_le_mul_of_nonneg_left hdot (mul_nonneg (sq_nonneg L) ht)]

theorem uncut (hr : B.rStar ≤ r) (hu : r ≤ 0.486) (ht : 0 ≤ t) (ht' : t ≤ R)
    (hd : 0 ≤ d) (hd' : d ≤ 0.065) :
    length r t + d/2 ≤ (r+d)/(√(1-t^2)+t*d) := by
  have hm : t ≤ endPoint r := ht'.trans (interval hr (by linarith)).1.le
  rw [length,min_eq_left hm]
  obtain ⟨hw,hw',_⟩ := root_bounds ht ht'
  let w := √(1-t^2)
  have hp : 0 < w := Power.Rpos.trans_le hw
  have hw₀ : 0.7 ≤ w := le_trans (by linarith [rRange.1]) hw
  have ht₀ : t ≤ 0.71 := ht'.trans (by linarith [rRange.2])
  have hw₁ : w ≤ 1 := hw'
  have hb : 0 ≤ 2*w-w^2-2*r*t-w*t*d := by
    have h₁ := mul_le_mul_of_nonneg_right hu ht
    have h₂ := mul_le_mul (mul_le_mul hw₁ ht₀ ht zero_le_one) hd' hd (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hw₀) (sub_nonneg.mpr hw₁)]
  change r/w + d/2 ≤ (r+d)/(w+t*d)
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith only [mul_nonneg hb hd]

theorem cube_gain (hr : B.rStar ≤ r) (hu : r ≤ 0.486) (ht : 0 ≤ t) (ht' : t ≤ R)
    (hd : 0 ≤ d) (hd' : d ≤ 0.065) :
    P r t + 2*d ≤ 4*π*B.rho/3*(enhanced r t d)^3 := by
  have hm : t ≤ endPoint r := ht'.trans (interval hr (by linarith)).1.le
  obtain ⟨hw,hw',_⟩ := root_bounds ht ht'
  have hr' : 0 < r := by linarith [B.rStar_bounds.1]
  have hp := Power.Rpos.trans_le hw
  have hl : r ≤ length r t := by
    rw [length,min_eq_left hm,le_div_iff₀ hp]
    exact mul_le_of_le_one_right hr'.le hw'
  have hlo := hr'.trans_le hl
  have hhi : length r t ≤ 0.688 := by
    rw [length,min_eq_left hm,div_le_iff₀ hp]
    linarith [rRange.1]
  have hρ := B.rho_pos
  unfold P enhanced
  rw [min_def]
  split
  · have h₁ := pow_le_pow_left₀ hlo.le hhi 3
    have h₂ := pow_le_pow_left₀ (by norm_num) (show 0.707 ≤ R by linarith [rRange.1]) 3
    have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub h₂ h₁) (mul_pos hρ pi_pos).le
    linarith only [h₃,B.density_bounds.1,hd']
  · have hs : 1 ≤ B.rho*π*length r t ^2 := by
      rw [← B.critical_scale]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [B.rStar_bounds.1])
        (hr.trans hl) 2) (mul_pos hρ pi_pos).le
    have ha := pow_le_pow_left₀ (by positivity) (uncut hr hu ht ht' hd hd') 3
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*π*B.rho/3 by positivity)
    linarith only [hb,mul_le_mul_of_nonneg_right hs hd,
      show 0 ≤ π*B.rho*length r t*d^2 by positivity,
      show 0 ≤ π*B.rho*d^3 by positivity]

open Rays Power

theorem radius_mass (hx : UnitSet X) {i : Fin X.card} (hr : B.Threshold X.card r)
    (h : 7 ≤ 12-kappa X (site X i)) : r < 0.486 := by
  have hh := sum_le_card_nsmul univ (weights X i) 1 (fun v _ => weights_le hx i v)
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  rw [← deficit_eq,B.deficit] at h
  have hn : (8:ℝ) ≤ X.card := by linarith
  apply B.threshold_upper (show 1 ≤ X.card from card_pos.mpr ⟨_,site_mem i⟩) hr (by norm_num)
  unfold B.chain
  have he := mul_le_mul_of_nonneg_right B.density_bounds.1.le
    (show 0 ≤ (X.card:ℝ)-1+4*0.486/3 by linarith)
  linarith

/-- Use the full gain of 0.13 for an inscribed ball of radius 0.065. Otherwise use triangular insertion. -/
def boost (X : Finset Space) (p : Space) :=
  if closedBall p 0.065 ⊆ Tube.hull X then 0.065 else Depth.depth (12-kappa X p)

theorem boost_bounds (X : Finset Space) (p : Space) : 0 ≤ boost X p ∧ boost X p ≤ 0.065 := by
  unfold boost
  split
  · norm_num
  exact Depth.depth_bounds _

theorem depth_le_boost (X : Finset Space) (p : Space) :
    Depth.depth (12-kappa X p) ≤ boost X p := by
  unfold boost
  split
  · exact (Depth.depth_bounds _).2
  exact le_rfl

theorem boost_ball (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X)
    (hm : 12-kappa X p ≤ 11) : closedBall p (boost X p) ⊆ Tube.hull X := by
  unfold boost
  split
  · assumption
  exact Depth.depth_ball hw hx hp rfl hm

theorem boosted_volume (hw : WeightedKissing) (hx : UnitSet X) (i : Fin X.card)
    (hr : B.Threshold X.card r) {m : ℝ} (he : m = 12-kappa X (site X i))
    (hm : 7 ≤ m) (hm' : m ≤ 11) {S : Set Space} (hs : S ⊆ sky X (site X i))
    (hS : MeasurableSet S) (ht : 0 ≤ t) (ht' : t ≤ R)
    (hv : ∀ u ∈ S, t = 0 ∨ ∃ q ∈ X, q ≠ site X i ∧ t ≤ ⟪u,direction (q-site X i)⟫) :
    (P r t + 2*boost X (site X i)) * angular.real S ≤ B.rho * volume.real
      (region X {site X i} ∩ parallel X r ∩ {x : Space | direction (x-site X i) ∈ S}) := by
  let p := site X i
  let d := boost X (site X i)
  have hp : p ∈ X := site_mem _
  have hic := boost_ball hw hx hp (he ▸ hm')
  obtain ⟨hd,hd'⟩ := boost_bounds X (site X i)
  have hu := (radius_mass hx hr (i := i) (he ▸ hm)).le
  have ha := (B.threshold_above_star (card_pos.mpr ⟨p,hp⟩) hr).le
  have h₀ := Power.Rpos.trans_le (root_bounds ht ht').1
  have hL : 0 < enhanced r t d := lt_min Rpos
    (div_pos (add_pos_of_pos_of_nonneg hr.1 hd)
      (add_pos_of_pos_of_nonneg h₀ (mul_nonneg ht hd)))
  have hsub : Cells.sectorBall p S (enhanced r t d) ⊆
      region X {p} ∩ parallel X r ∩ {x : Space | direction (x-p) ∈ S} := by
    rintro x ⟨hdir,hx'⟩
    refine ⟨⟨ray_reverse hx hp (ball_subset_ball (min_le_left _ _) hx') (hs hdir),?_⟩,hdir⟩
    have h₃ : ‖x-p‖ ≤ enhanced r t d := (show ‖x-p‖ < enhanced r t d by
      rwa [← dist_eq_norm,← mem_ball]).le
    rcases hv _ hdir with hz|⟨q,hq,hne,hdot⟩
    · have he₀ : enhanced r t d ≤ d+r := by
        simp [enhanced,hz,add_comm r d]
      have hh := closedBall_add_closedBall hd hr.1.le p (0:Space)
      rw [add_zero] at hh
      have hi : x ∈ closedBall p (boost X (site X i)+r) := mem_closedBall.mpr
        ((dist_eq_norm _ _).le.trans (h₃.trans he₀))
      rw [← hh] at hi
      exact Set.add_subset_add_right hic hi
    have hn : ‖direction (x-p)‖ = 1 := by simpa [unit,mem_sphere] using (hs hdir).1
    have hq' : 1 ≤ ‖q-p‖ := by
      rw [← sq_le_sq₀ zero_le_one (norm_nonneg _),one_pow]
      exact hx hq hp hne
    have hv₁ : ‖direction (q-p)‖ = 1 := by
      simpa [unit,mem_sphere] using unit_mem (sub_ne_zero.mpr hne)
    have hv₂ : p+direction (q-p) ∈ Tube.hull X := by
      exact (convex_convexHull ℝ (X:Set Space)).add_smul_mem
        (subset_convexHull ℝ _ hp) (y := q-p) (by simpa using subset_convexHull ℝ (X:Set Space) hq)
        (show ‖q-p‖⁻¹ ∈ Set.Icc (0:ℝ) 1 from ⟨by positivity,inv_le_one_of_one_le₀ hq'⟩)
    have he' := enhanced_ray hic hd hr.1.le ht ht' hn hv₁ hv₂ hdot (norm_nonneg _) h₃
    rwa [radial_id,add_sub_cancel] at he'
  have h₃ := measureReal_mono (μ := volume) hsub (measure_ne_top_of_subset
    (Set.inter_subset_left.trans Set.inter_subset_left) (region_finite _ _))
  rw [Cells.sector_volume hL hS] at h₃
  refine (mul_le_mul_of_nonneg_right (cube_gain ha hu ht ht' hd hd') measureReal_nonneg).trans ?_
  change _ * (enhanced r t d)^3 * angular.real S ≤ B.rho *
    volume.real (region X {p} ∩ parallel X r ∩ {x : Space | direction (x-p) ∈ S})
  linarith only [mul_le_mul_of_nonneg_left h₃ B.rho_pos.le]

/-- Apply insertion and gain to the geometric cell. At t = 0 the inscribed ball suffices. -/
theorem gained_volume (hw : WeightedKissing) (hx : UnitSet X) (i : Fin X.card)
    (hr : B.Threshold X.card r) {m : ℝ} (he : m = 12-kappa X (site X i))
    (hm : 7 ≤ m) (hm' : m ≤ 11) {S : Set Space} (hs : S ⊆ sky X (site X i))
    (hS : MeasurableSet S) (ht : 0 ≤ t) (ht' : t ≤ R)
    (hv : ∀ u ∈ S, t = 0 ∨ ∃ q ∈ X, q ≠ site X i ∧ t ≤ ⟪u,direction (q-site X i)⟫) :
    (P r t + 2*Depth.depth m) * angular.real S ≤ B.rho * volume.real
      (region X {site X i} ∩ parallel X r ∩ {x : Space | direction (x-site X i) ∈ S}) := by
  refine le_trans ?_ (boosted_volume hw hx i hr he hm hm' hs hS ht ht' hv)
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  rw [he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (depth_le_boost X _) (by norm_num))

end Liu.Link.Flux
end
end

/-!
## Integration — Integrating a direction-dependent projection bound

Push retained volume to directions and approximate the integrand by layers of normalized solid
angle.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Power Oler.Rays MeasureTheory Real Metric Finset

variable {X : Finset Space} {p : Space} {r : ℝ}

theorem sky_compact (X : Finset Space) (p : Space) : IsCompact (sky X p) :=
  (isCompact_sphere (0:Space) 1).inter_right
    ((clear_closed X p).preimage (by unfold onSphere; fun_prop : Continuous (onSphere p R)))

/-- Volume retained over the direction set S. -/
def kept (X : Finset Space) (p : Space) (r : ℝ) : Measure Space :=
  (volume.restrict (region X {p} ∩ parallel X r)).map (fun x => direction (x-p))

instance (X : Finset Space) (p : Space) (r : ℝ) : IsFiniteMeasure (kept X p r) := by
  let : IsFiniteMeasure (volume.restrict (region X {p} ∩ parallel X r)) :=
    isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset Set.inter_subset_left (region_finite _ _))
  unfold kept
  infer_instance

theorem kept_apply {S : Set Space} (hs : MeasurableSet S) :
    (kept X p r).real S =
      volume.real (region X {p} ∩ parallel X r ∩ {x | direction (x-p) ∈ S}) := by
  have h : Measurable (fun x => direction (x-p)) := direction_meas.comp (by fun_prop :
    Measurable (fun x : Space => x-p))
  rw [kept,measureReal_def,Measure.map_apply h hs,Measure.restrict_apply (h hs),Set.inter_comm]
  rfl

theorem integrate_layers {K : Set Space} (hK : IsCompact K) (ν : Measure Space)
    [IsFiniteMeasure ν] {T g : Space → ℝ} (ht : Continuous T) (hg : Continuous g)
    {D : Set Space} (hd : D ⊆ K) (hdm : MeasurableSet D)
    (hl : ∀ S ⊆ K, MeasurableSet S → ∀ v ∈ K, (∀ u ∈ S, T v ≤ T u) →
      g v * angular.real S ≤ B.rho * ν.real S) :
    (∫ u in D, g u ∂angular) ≤ B.rho * ν.real D := by
  let := angular_prob
  have hi : IntegrableOn g K angular := hg.continuousOn.integrableOn_compact hK
  obtain ⟨a,ha⟩ := hK.bddBelow_image hg.continuousOn
  obtain ⟨b,hb⟩ := hK.bddAbove_image hg.continuousOn
  apply le_of_forall_pos_le_add
  intro ε hε
  let good (S : Set Space) : Prop :=
    (∫ u in S, g u ∂angular) ≤ B.rho * ν.real S + ε * angular.real S
  have band (S : Set Space) (hs : S ⊆ K) (hm : MeasurableSet S) (c : ℝ)
      (lo : ∀ u ∈ S, c ≤ g u) (up : ∀ u ∈ S, g u ≤ c+ε) : good S := by
    rcases S.eq_empty_or_nonempty with h|hn
    · simp [h,good]
    obtain ⟨v,hv,hmin⟩ := (hK.closure_of_subset hs).exists_isMinOn hn.closure ht.continuousOn
    have hv' := closure_minimal hs hK.isClosed hv
    have hc : c ≤ g v := closure_minimal (show S ⊆ {x | c ≤ g x} from fun _ hx => lo _ hx)
      (isClosed_le continuous_const hg) hv
    have hh := hl S hs hm v hv' (fun u hu => hmin (subset_closure hu))
    have h₁ := setIntegral_mono_on (hi.mono_set hs) (g := fun _ => c+ε) (integrableOn_const) hm up
    rw [setIntegral_const,smul_eq_mul] at h₁
    unfold good
    linarith only [h₁,hh,mul_le_mul_of_nonneg_right hc
      (measureReal_nonneg : 0 ≤ angular.real S)]
  have step (n : ℕ) (S : Set Space) (hs : S ⊆ K) (hm : MeasurableSet S)
      (up : ∀ u ∈ S, g u ≤ a+n*ε) : good S := by
    induction n generalizing S with
    | zero =>
      refine band S hs hm a (fun u hu => ha ⟨u,hs hu,rfl⟩) ?_
      intro u hu
      simpa using (up u hu).trans (by simp [hε.le] : a+(↑(0:ℕ):ℝ)*ε ≤ a+ε)
    | succ n ih =>
      let D := {u | g u ≤ a+n*ε}
      have hd : MeasurableSet D := (isClosed_le hg continuous_const).measurableSet
      have h₁ := ih (S ∩ D) (Set.inter_subset_left.trans hs) (hm.inter hd) (fun _ h => h.2)
      have h₂ := band (S \ D) (Set.sdiff_subset.trans hs) (hm.diff hd) (a+n*ε)
        (fun u h => le_of_not_ge h.2) (fun u h => by
          have hh := up u h.1
          rw [Nat.cast_succ] at hh
          linarith)
      have hdj : Disjoint (S ∩ D) (S \ D) := Set.disjoint_sdiff_inter.symm
      have h₃ := setIntegral_union hdj (hm.diff hd)
        (hi.mono_set (Set.inter_subset_left.trans hs)) (hi.mono_set (Set.sdiff_subset.trans hs))
      have h₄ := measureReal_union (μ := ν) hdj (hm.diff hd)
      have h₅ := measureReal_union (μ := angular) hdj (hm.diff hd)
      rw [Set.inter_union_sdiff] at h₃ h₄ h₅
      unfold good at *
      rw [h₃,h₄,h₅,mul_add,mul_add]
      linarith only [h₁,h₂]
  obtain ⟨n,hn⟩ := exists_nat_ge ((b-a)/ε)
  have h₁ := step n D hd hdm (fun u hu =>
    (show g u ≤ b from hb ⟨u,hd hu,rfl⟩).trans (by linarith [(div_le_iff₀ hε).mp hn]))
  exact h₁.trans (add_le_add_right (mul_le_of_le_one_right hε.le measureReal_le_one) _)

/-- T is the maximum of zero and finitely many projections, even for an empty direction set. -/
def projection (V : Finset Space) (u : Space) :=
  (insert (0:Space) V).sup' (insert_nonempty _ _) (fun v => ⟪u,v⟫)

theorem projection_cont (V : Finset Space) : Continuous (projection V) :=
  Continuous.finset_sup'_apply (f := fun v u : Space => ⟪u,v⟫)
    (insert_nonempty _ _) (by intros; fun_prop)

theorem projection_nn (V : Finset Space) (u : Space) : 0 ≤ projection V u := by
  have hh := le_sup' (fun v : Space => ⟪u,v⟫) (mem_insert_self (0:Space) V)
  rw [inner_zero_right] at hh
  exact hh

theorem projection_max {V : Finset Space} {u : Space} {t : ℝ}
    (h : t ≤ projection V u) (ht : 0 ≤ t) :
    t = 0 ∨ ∃ v ∈ V, t ≤ ⟪u,v⟫ := by
  obtain ⟨v,hv,he⟩ := exists_mem_eq_sup' (insert_nonempty (0:Space) V) (fun v => ⟪u,v⟫)
  have hh := h.trans_eq he
  rcases mem_insert.mp hv with rfl|hv
  · rw [inner_zero_right] at hh
    exact Or.inl (le_antisymm hh ht)
  exact Or.inr ⟨v,hv,hh⟩

theorem continuous_density (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (V : Finset Space) :
    Continuous (fun u => P r (projection V u)) := by
  have hn (u : Space) : √(1-(min (projection V u) (endPoint r))^2) ≠ 0 := by
    have hl := le_min (projection_nn V u) (Rpos.le.trans (interval hr hu).1.le)
    have hh := (min_le_right (projection V u) (endPoint r)).trans (interval hr hu).2.le
    exact (sqrt_pos.mpr (by nlinarith)).ne'
  have h := projection_cont V
  unfold P length
  fun_prop (disch := exact hn _)

theorem integral_on (hx : UnitSet X) (hp : p ∈ X) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    {V : Finset Space} (hv : ∀ v ∈ V, ‖v‖ = 1 ∧ p+(0.55:ℝ) • v ∈ Tube.hull X)
    {S : Set Space} (hs : S ⊆ sky X p) (hm : MeasurableSet S) :
    (∫ u in S, P r (projection V u) ∂angular) ≤ B.rho * (kept X p r).real S := by
  apply integrate_layers (sky_compact X p) _ (projection_cont V) (continuous_density hr hu V) hs hm
  intro A ha ma v _ hmin
  rw [kept_apply ma]
  exact retained_volume hx hp ma ha hr hu (projection_nn _ _) (fun u h => by
    rcases projection_max (hmin u h) (projection_nn _ _) with h₀|⟨w,hw,h₁⟩
    · exact Or.inl h₀
    exact Or.inr ⟨w,(hv w hw).1,(hv w hw).2,h₁⟩)

theorem kept_bound (X : Finset Space) (p : Space) (r : ℝ) :
    (kept X p r).real (sky X p) ≤ volume.real (region X {p} ∩ parallel X r) := by
  rw [kept_apply (sky_meas ..)]
  exact measureReal_mono Set.inter_subset_left (measure_ne_top_of_subset
    Set.inter_subset_left (region_finite _ _))

/-- The integral of P(T) in (7.3) allows auxiliary directions satisfying the segment condition at 0.55. -/
theorem exposed_integral (hx : UnitSet X) (hp : p ∈ X) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    {V : Finset Space} (hv : ∀ v ∈ V, ‖v‖ = 1 ∧ p+(0.55:ℝ) • v ∈ Tube.hull X) :
    (∫ u in sky X p, P r (projection V u) ∂angular) ≤
      B.rho * volume.real (region X {p} ∩ parallel X r) :=
  (integral_on hx hp hr hu hv (Set.Subset.refl _) (sky_meas ..)).trans
    (mul_le_mul_of_nonneg_left (kept_bound ..) B.rho_pos.le)

/-- Directions supplied by all actual neighbors. -/
def neighbours (X : Finset Space) (p : Space) :=
  (X.erase p).image fun q => direction (q-p)

theorem neighbour_segments (hx : UnitSet X) (hp : p ∈ X) :
    ∀ v ∈ neighbours X p, ‖v‖ = 1 ∧ p+(0.55:ℝ) • v ∈ Tube.hull X := by
  intro v hv
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  exact ⟨by simpa [unit,mem_sphere] using unit_mem (sub_ne_zero.mpr hne),
    actual_ray hx hp hq hne.symm⟩

/-- The Section 11 gain covers every exposed direction with T ≤ R. -/
theorem boosted_integral (hw : WeightedKissing) (hx : UnitSet X) (i : Fin X.card)
    (hr : B.Threshold X.card r) {m : ℝ} (he : m = 12-kappa X (site X i))
    (hm : 7 ≤ m) (hm' : m ≤ 11) :
    let p := site X i
    let T := projection (neighbours X p)
    (∫ u in sky X p, P r (T u) ∂angular) +
      2*boost X (site X i) * angular.real (sky X p ∩ {u | T u ≤ R}) ≤
      B.rho * volume.real (region X {p} ∩ parallel X r) := by
  let p := site X i
  let T := projection (neighbours X p)
  let D := {u | T u ≤ R}
  let K := sky X p
  let f := fun u => P r (T u)
  let ν := kept X p r
  let _ := angular_prob
  have hp : p ∈ X := site_mem i
  have hl := (B.threshold_above_star (card_pos.mpr ⟨p,hp⟩) hr).le
  have hu : r ≤ 0.496 := by linarith [radius_mass hx hr (i := i) (he ▸ hm)]
  have ht : Continuous T := projection_cont _
  have hf : Continuous f := continuous_density hl hu _
  have hk : IsCompact K := sky_compact X p
  have hd : IsClosed D := isClosed_le ht continuous_const
  have hkd := hk.inter_right hd
  have hi : IntegrableOn f K angular := hf.continuousOn.integrableOn_compact hk
  have h₁ : (∫ u in K ∩ D, f u + 2*boost X (site X i) ∂angular) ≤
      B.rho * ν.real (K ∩ D) := by
    apply integrate_layers hkd ν ht (hf.add continuous_const) (Set.Subset.refl _) hkd.measurableSet
    intro A ha ma v hv hmin
    rw [show ν = kept X p r from rfl,kept_apply ma]
    apply boosted_volume hw hx i hr he hm hm' (ha.trans Set.inter_subset_left) ma
      (projection_nn _ _) hv.2
    intro u h
    rcases projection_max (hmin u h) (projection_nn _ _) with hz|⟨w,hw',hw''⟩
    · exact Or.inl hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hw'
    exact Or.inr ⟨q,(mem_erase.mp hq).2,(mem_erase.mp hq).1,hw''⟩
  have hs := hk.measurableSet.diff hd.measurableSet
  have h₂ : (∫ u in K \ D, f u ∂angular) ≤ B.rho * ν.real (K \ D) :=
    integral_on hx hp hl hu (neighbour_segments hx hp) Set.sdiff_subset hs
  have hdj : Disjoint (K ∩ D) (K \ D) := Set.disjoint_sdiff_inter.symm
  have h₃ := setIntegral_union hdj hs
    (hi.mono_set Set.inter_subset_left) (hi.mono_set Set.sdiff_subset)
  have h₄ := measureReal_union (μ := ν) hdj hs
  rw [Set.inter_union_sdiff] at h₃ h₄
  rw [integral_add (hi.mono_set Set.inter_subset_left) (integrableOn_const),
    setIntegral_const,smul_eq_mul] at h₁
  change (∫ u in K, f u ∂angular) + 2*boost X (site X i) * angular.real (K ∩ D) ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left (kept_bound X p r) B.rho_pos.le)
  change _ ≤ B.rho * ν.real K
  rw [h₃,h₄]
  linarith only [h₁,h₂]

theorem depth_integral (hw : WeightedKissing) (hx : UnitSet X) (i : Fin X.card)
    (hr : B.Threshold X.card r) {m : ℝ} (he : m = 12-kappa X (site X i))
    (hm : 7 ≤ m) (hm' : m ≤ 11) :
    let p := site X i
    let T := projection (neighbours X p)
    (∫ u in sky X p, P r (T u) ∂angular) +
      2*Depth.depth m * angular.real (sky X p ∩ {u | T u ≤ R}) ≤
      B.rho * volume.real (region X {p} ∩ parallel X r) := by
  refine le_trans ?_ (boosted_integral hw hx i hr he hm hm')
  apply add_le_add le_rfl
  rw [he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (depth_le_boost X _)
    (by norm_num)) measureReal_nonneg

end Liu.Link.Flux
end
end

/-! ## NormalCone — The exterior angle as normalized area of the zero set of T, including auxiliary directions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace Pointwise
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays Oler.Power MeasureTheory Real Metric Finset Tube

variable {X V : Finset Space} {p u : Space}

theorem projection_zero :
    projection V u = 0 ↔ ∀ v ∈ V, ⟪u,v⟫ ≤ 0 := by
  constructor
  · intro h v hv
    exact (le_sup' (fun v => ⟪u,v⟫) (show v ∈ insert (0:Space) V from mem_insert_of_mem hv)).trans_eq h
  intro h
  apply le_antisymm _ (projection_nn ..)
  apply sup'_le
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · simp
  exact h v hv

theorem neighbour_zero :
    projection (neighbours X p) u = 0 ↔ ∀ q ∈ X, ⟪u,q⟫ ≤ ⟪u,p⟫ := by
  rw [projection_zero]
  constructor
  · intro h q hq
    by_cases he : q=p
    · rw [he]
    have hh := h _ (mem_image_of_mem (fun q => direction (q-p)) (mem_erase.mpr ⟨he,hq⟩))
    rw [direction,real_inner_smul_right,inner_sub_right] at hh
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh
      (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr he))))
  intro h v hv
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  rw [direction,real_inner_smul_right,inner_sub_right]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (h q (mem_erase.mp hq).2))

theorem augmented_zero (hs : neighbours X p ⊆ V)
    (hv : ∀ v ∈ V, p+(0.55:ℝ) • v ∈ hull X) :
    projection V u = 0 ↔ ∀ q ∈ X, ⟪u,q⟫ ≤ ⟪u,p⟫ := by
  constructor
  · exact fun h => neighbour_zero.mp (projection_zero.mpr fun v h' => projection_zero.mp h v (hs h'))
  intro h
  have hc : hull X ⊆ {q | ⟪u,q⟫ ≤ ⟪u,p⟫} := convexHull_min (fun q hq => h q hq)
    (by
      intro x hx y hy a b ha hb hsum
      change ⟪u,x⟫ ≤ _ at hx
      change ⟪u,y⟫ ≤ _ at hy
      change ⟪u,a • x + b • y⟫ ≤ _
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
        (by rw [← add_mul,hsum,one_mul]))
  apply projection_zero.mpr
  intro v hv'
  have hh : ⟪u,p+(0.55:ℝ) • v⟫ ≤ ⟪u,p⟫ := hc (hv v hv')
  rw [inner_add_right,real_inner_smul_right] at hh
  linarith

theorem no_ties (X : Finset Space) (p : Space) :
    ∀ᵐ x : Space ∂volume, ∀ q ∈ X, q ≠ p → ⟪x-p,q⟫ ≠ ⟪x-p,p⟫ := by
  refine (ae_ball_iff X.countable_toSet).mpr ?_
  intro q _
  by_cases he : q=p
  · exact Filter.Eventually.of_forall fun _ h => (h he).elim
  let w := q-p
  have hn : w ≠ 0 := sub_ne_zero.mpr he
  have hv : (ℝ ∙ w)ᗮ ≠ ⊤ := fun h => hn (by
    have h₁ : w ∈ ℝ ∙ w := Submodule.mem_span_singleton_self _
    simpa [(Submodule.orthogonal_eq_top_iff _).mp h] using h₁)
  rw [ae_iff]
  apply measure_mono_null (t := (fun x => x + -p) ⁻¹' (↑((ℝ ∙ w)ᗮ) : Set Space))
  · intro x hx
    refine (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ) (u := w)
      (v := x-p)).mpr ?_
    rw [real_inner_comm,show w = q-p from rfl,inner_sub_right]
    exact sub_eq_zero.mpr (by_contradiction fun h => hx (fun _ => h))
  rw [measure_preimage_add_right,volume.addHaar_submodule _ hv]

def zeros (V : Finset Space) := unit ∩ {u | projection V u = 0}

theorem zero_cone (hp : p ∈ X) (hs : neighbours X p ⊆ V)
    (hv : ∀ v ∈ V, p+(0.55:ℝ) • v ∈ hull X) :
    Cells.sectorBall p (zeros V) 1 =ᵐ[volume] piece X 1 {p} := by
  have h₁ : ∀ᵐ x : Space ∂volume, x ≠ p := by rw [ae_iff]; simp
  have h₂ : ∀ᵐ x : Space ∂volume, x ∉ sphere p 1 := by
    rw [ae_iff]; simp only [not_not,Set.ofPred_mem_eq]; exact volume.addHaar_sphere p 1
  filter_upwards [h₁,h₂,no_ties X p] with x hx hx' hq
  have hn := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hh : x ∈ piece X 1 {p} ↔ x-p ∈ fibre X {p} 1 := by
    rw [piece,show hull {p} = {p} by simp [hull],Set.mem_add]
    constructor
    · rintro ⟨u,hu,v,hv',rfl⟩
      rw [Set.mem_singleton_iff.mp hu,add_sub_cancel_left]
      exact hv'
    exact fun h => ⟨p,rfl,x-p,h,add_sub_cancel ..⟩
  change x ∈ Cells.sectorBall p (zeros V) 1 ↔ x ∈ piece X 1 {p}
  rw [hh]
  constructor
  · rintro ⟨⟨_,h⟩,hb⟩
    have hu := (augmented_zero hs hv).mp h
    refine ⟨(dist_eq_norm x p).symm.le.trans (mem_ball.mp hb).le,⟪x-p,p⟫,?_⟩
    intro q hm
    have he := hu q hm
    rw [direction,real_inner_smul_left,real_inner_smul_left] at he
    refine ⟨le_of_mul_le_mul_left he hn,?_⟩
    rw [mem_singleton]
    exact ⟨fun he => by_contradiction fun hn => hq q hm hn he,fun he => by rw [he]⟩
  rintro ⟨ha,c,hc⟩
  refine ⟨⟨unit_mem (sub_ne_zero.mpr hx),(augmented_zero hs hv).mpr ?_⟩,?_⟩
  · intro q hm
    rw [direction,real_inner_smul_left,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left ((hc q hm).1.trans_eq
      ((hc p hp).2.mpr (mem_singleton_self p)).symm) hn.le
  rw [mem_ball,dist_eq_norm]
  rw [mem_sphere,dist_eq_norm] at hx'
  exact ha.lt_of_ne hx'

theorem exterior_eq (i : Fin X.card) (hs : neighbours X (site X i) ⊆ V)
    (hv : ∀ v ∈ V, site X i+(0.55:ℝ) • v ∈ hull X) :
    exterior X i = angular.real (zeros V) := by
  have hm : MeasurableSet (zeros V) :=
    unit_meas.inter (isClosed_eq (projection_cont V) continuous_const).measurableSet
  rw [exterior,← measureReal_congr (zero_cone (site_mem i) hs hv),
    Cells.sector_volume one_pos hm,one_pow,mul_one,mul_div_cancel_left₀ _ (by positivity)]

end Liu.Link.Flux
end
end
