module

public import Packing.NormalCone
public import Kepler.Geom.LuneVolume

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace

/-! ## Lune — Two-direction lunes in Section 11 from positive affine cones in the Kepler library -/
namespace Liu.Link.Flux.Polar
open Oler Oler.Rays MeasureTheory Real Metric Kepler.Geom

variable {a b w p q : Space}

/-- Oriented sign difference. Off-sphere values do not affect angular. -/
def lune (a b : Space) := {u : Space | 0 < ⟪u,a⟫ ∧ ⟪u,b⟫ < 0}

theorem meas (a b : Space) : MeasurableSet (lune a b) := by
  change MeasurableSet ({u : Space | 0 < ⟪u,a⟫} ∩ {u : Space | ⟪u,b⟫ < 0})
  apply MeasurableSet.inter <;> apply IsOpen.measurableSet <;> apply isOpen_lt <;> fun_prop

private theorem pos_aff {x : Space} (hx : x ∈ affGt {0,w} {p,q})
    (hw : ⟪w,a⟫ = 0) (hp : 0 ≤ ⟪p,a⟫) (hq : 0 ≤ ⟪q,a⟫)
    (h : 0 < ⟪p,a⟫ ∨ 0 < ⟪q,a⟫) : 0 < ⟪x,a⟫ := by
  obtain ⟨f,hf,rfl,hpos,_⟩ := hx
  rw [sum_inner]
  apply Finset.sum_pos'
  · intro v hv
    rw [real_inner_smul_left]
    rcases hf.mem_toFinset.mp hv with h|h
    · rcases h with rfl|h
      · simp
      rw [Set.mem_singleton_iff.mp h,hw,mul_zero]
    apply mul_nonneg (hpos v h).le
    rcases h with rfl|h
    · exact hp
    rwa [Set.mem_singleton_iff.mp h]
  rcases h with h|h
  · exact ⟨p,by simp,by rw [real_inner_smul_left]; exact mul_pos (hpos _ (by simp)) h⟩
  exact ⟨q,by simp,by rw [real_inner_smul_left]; exact mul_pos (hpos _ (by simp)) h⟩

private theorem off_axis (hn : w ≠ 0) (hw : ⟪w,a⟫ = 0) (hp : ⟪p,a⟫ ≠ 0) :
    ¬ Collinear3 0 w p := by
  intro hc
  obtain ⟨k,hk⟩ := (collinear3_iff_smul hn).mp hc
  simp only [sub_zero] at hk
  apply hp
  rw [hk,real_inner_smul_left,hw,mul_zero]

private theorem dihedral (hn : w ≠ 0) (hp : ⟪p,w⟫ = 0) (hq : ⟪q,w⟫ = 0)
    {t d : ℝ} (hd : 0 < d) (h₁ : ‖p‖^2 = d) (h₂ : ‖q‖^2 = d) (h₃ : ⟪p,q⟫ = t*d) :
    dihV 0 w p q = arccos t := by
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr hn
  have he : ‖p‖ = ‖q‖ := by nlinarith [norm_nonneg p,norm_nonneg q]
  simp only [dihV,sub_zero,← inner_eq_dot,hp,hq,zero_smul,real_inner_self_eq_norm_sq]
  simp only [arcV,show WithLp.ofLp (0:Space) = 0 from rfl,sub_zero,← inner_eq_dot,dist_zero_right,
    real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖w‖),h₃,← he]
  congr 1
  rw [show ‖w‖^2*‖p‖*(‖w‖^2*‖p‖) = (‖w‖^2)^2*d by rw [← h₁]; ring]
  field_simp

theorem lune_lower (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hl : -1 < ⟪a,b⟫) (hr : ⟪a,b⟫ < 1) :
    arccos ⟪a,b⟫ ≤ 2*π*angular.real (lune a b) := by
  let t := ⟪a,b⟫
  let d := 1-t^2
  let w := Triangle.normal a b
  let p := a - t • b
  let q := t • a - b
  have hd : 0 < d := by unfold d t; nlinarith
  have hw : ‖w‖^2 = d := by simp [w,Triangle.gram,ha,hb,d,t]
  have hn : w ≠ 0 := by intro h; simp [h] at hw; linarith
  obtain ⟨h₁,h₂⟩ := Triangle.perpendicular a b
  have hw₁ : ⟪w,a⟫ = 0 := h₁
  have hw₂ : ⟪w,b⟫ = 0 := h₂
  have haa : ⟪a,a⟫ = 1 := by simp [ha]
  have hbb : ⟪b,b⟫ = 1 := by simp [hb]
  have hab : ⟪a,b⟫ = t := rfl
  have hba : ⟪b,a⟫ = t := real_inner_comm _ _
  have hp : ⟪p,a⟫ = d := by rw [inner_sub_left,real_inner_smul_left,haa,hba]; unfold d; ring
  have hp' : ⟪p,b⟫ = 0 := by rw [inner_sub_left,real_inner_smul_left,hab,hbb]; ring
  have hq : ⟪q,a⟫ = 0 := by rw [inner_sub_left,real_inner_smul_left,haa,hba]; ring
  have hq' : ⟪q,b⟫ = -d := by rw [inner_sub_left,real_inner_smul_left,hab,hbb]; unfold d; ring
  have he : dihV 0 w p q = arccos t := by
    apply dihedral hn _ _ hd
    · rw [← real_inner_self_eq_norm_sq]
      change ⟪p,a-t • b⟫ = d
      rw [inner_sub_right,real_inner_smul_right,hp,hp']; ring
    · rw [← real_inner_self_eq_norm_sq]
      change ⟪q,t • a-b⟫ = d
      rw [inner_sub_right,real_inner_smul_right,hq,hq']; ring
    · change ⟪p,t • a-b⟫ = t*d
      rw [inner_sub_right,real_inner_smul_right,hp,hp']; ring
    · rw [real_inner_comm,inner_sub_right,real_inner_smul_right,hw₁,hw₂]; ring
    · rw [real_inner_comm,inner_sub_right,real_inner_smul_right,hw₁,hw₂]; ring
  have hvol := volume_ball_affGt (by norm_num : (0:ℝ) ≤ 1)
    (off_axis hn hw₁ (show ⟪p,a⟫ ≠ 0 by linarith))
    (off_axis hn hw₂ (show ⟪q,b⟫ ≠ 0 by linarith))
    hn (by rw [he]; exact (arccos_lt_pi.mpr hl).ne)
  rw [he] at hvol
  have hs : ball (0:Space) 1 ∩ affGt {0,w} {p,q} ⊆
      direction ⁻¹' lune a b ∩ ball (0:Space) 1 := by
    rintro x ⟨hx,hy⟩
    have hxa := pos_aff hy hw₁ (by linarith) hq.ge (.inl (by linarith))
    have hxb := pos_aff hy (a := -b) (by rw [inner_neg_right,hw₂,neg_zero])
      (by rw [inner_neg_right,hp']; simp) (by rw [inner_neg_right,hq']; linarith)
      (.inr (by rw [inner_neg_right,hq']; linarith))
    rw [inner_neg_right] at hxb
    have hne : x ≠ 0 := by intro hh; simp [hh] at hxa
    have hi := inv_pos.mpr (norm_pos_iff.mpr hne)
    refine ⟨⟨?_,?_⟩,hx⟩
    · rw [direction,real_inner_smul_left]; exact mul_pos hi hxa
    rw [direction,real_inner_smul_left]
    exact mul_neg_of_pos_of_neg hi (by linarith)
  have h := measureReal_mono (μ := volume) hs (measure_ne_top_of_subset Set.inter_subset_right
    measure_ball_lt_top.ne)
  rw [measureReal_def,hvol,ENNReal.toReal_ofReal (by have := arccos_nonneg t; positivity)] at h
  rw [angular_real (meas a b)]
  calc
    _ = 2*π*(3/(4*π)*(arccos t * 2 * 1^3/3)) := by unfold t; field_simp; ring
    _ ≤ _ := by gcongr

end Liu.Link.Flux.Polar

/-! ## LuneArea — Exact area of a spherical lune including angles zero and π -/
namespace Liu.Link.Flux.Polar
open Oler Oler.Rays MeasureTheory Real Metric
local instance : IsProbabilityMeasure angular := angular_prob

variable {a b : Space}

theorem antipodal {S : Set Space} (hs : MeasurableSet S) :
    angular.real (Neg.neg ⁻¹' S) = angular.real S := by
  rw [angular_real (measurable_neg hs),angular_real hs,
    ← (Measure.measurePreserving_neg (volume : Measure Space)).measureReal_preimage
      ((direction_meas hs).inter measurableSet_ball).nullMeasurableSet]
  congr 2
  ext x
  simp [direction,mem_ball]

theorem nontie (ha : ‖a‖ = 1) : ∀ᵐ u : Space ∂angular, ⟪u,a⟫ ≠ 0 := by
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  apply Measure.ae_smul_measure
  apply (ae_map_iff direction_meas.aemeasurable
    (show MeasurableSet {u : Space | ⟪u,a⟫ ≠ 0} from
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet.compl)).mpr
  apply ae_restrict_of_ae
  filter_upwards [no_ties {a} 0] with u hu
  have h := hu a (by simp) hn
  simp only [sub_zero,inner_zero_right] at h
  have hne : u ≠ 0 := by intro he; simp [he] at h
  rw [direction,real_inner_smul_left]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hne)) h

theorem mass : angular.real Set.univ = 1 := by
  rw [measureReal_def,measure_univ,ENNReal.toReal_one]

theorem hemisphere (ha : ‖a‖ = 1) :
    angular.real {u : Space | 0 < ⟪u,a⟫} = 1/2 := by
  let S := {u : Space | 0 < ⟪u,a⟫}
  have hm : MeasurableSet S := by unfold S; apply IsOpen.measurableSet; apply isOpen_lt <;> fun_prop
  have he : Neg.neg ⁻¹' S =ᵐ[angular] Sᶜ := by
    filter_upwards [nontie ha] with u hu
    simp only [Set.mem_preimage,S,Set.mem_ofPred_eq,inner_neg_left,Set.mem_compl_iff]
    simp only [neg_pos,not_lt]
    exact (lt_iff_le_and_ne).trans (and_iff_left hu)
  have hh := antipodal hm
  rw [measureReal_congr he,measureReal_compl hm,mass] at hh
  change angular.real S = _
  linarith

theorem lune_area (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    2*π*angular.real (lune a b) = arccos ⟪a,b⟫ := by
  have hab := abs_real_inner_le_norm a b
  rw [ha,hb,one_mul] at hab
  obtain ⟨hl,hr⟩ := abs_le.mp hab
  rcases hl.eq_or_lt with h|hl
  · have he : b = -a := by
      apply sub_eq_zero.mp
      rw [← norm_eq_zero]
      have hh : ‖b - -a‖^2 = 0 := by
        rw [norm_sub_sq_real,norm_neg,ha,hb,inner_neg_right,real_inner_comm,← h]; norm_num
      nlinarith
    have hh : lune a b = {u | 0 < ⟪u,a⟫} := by ext; simp [lune,he]
    rw [hh,hemisphere ha,← h,arccos_neg_one]; ring
  rcases hr.eq_or_lt with h|hr
  · have he : a = b := by
      apply sub_eq_zero.mp
      rw [← norm_eq_zero]
      have hh : ‖a-b‖^2 = 0 := by rw [norm_sub_sq_real,ha,hb,h]; norm_num
      nlinarith
    have hh : lune a b = ∅ := Set.eq_empty_of_forall_notMem fun u hu =>
      (lt_asymm hu.1 (show ⟪u,a⟫ < 0 from he.symm ▸ hu.2))
    rw [hh,measureReal_empty,mul_zero,h,arccos_one]
  have hdis : Disjoint (lune a b) (lune a (-b)) := by
    refine Set.disjoint_left.mpr fun u hu hv => ?_
    have h := hv.2
    rw [inner_neg_right] at h
    linarith [hu.2]
  have hsub : lune a b ∪ lune a (-b) ⊆ {u : Space | 0 < ⟪u,a⟫} :=
    fun _ hu => hu.elim (fun h => h.1) (fun h => h.1)
  have h₁ := measureReal_mono (μ := angular) hsub
  rw [measureReal_union hdis (meas _ _),hemisphere ha] at h₁
  have h₂ := lune_lower ha (show ‖-b‖ = 1 by rwa [norm_neg])
    (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith)
  rw [inner_neg_right,arccos_neg] at h₂
  exact le_antisymm (by linarith [mul_le_mul_of_nonneg_left h₁ pi_pos.le]) (lune_lower ha hb hl hr)

end Liu.Link.Flux.Polar

/-!
## PolarArea — Polar cone for two components

Almost everywhere the three signs agree or change from positive to negative exactly once in cyclic
order. This includes degenerate cases.
-/
namespace Liu.Link.Flux.Polar
open Oler Oler.Rays MeasureTheory Real Metric
local instance : IsProbabilityMeasure angular := angular_prob

variable {a b c : Space} {V : Finset Space}

def negative (a b c : Space) := {u : Space | ⟪u,a⟫ < 0 ∧ ⟪u,b⟫ < 0 ∧ ⟪u,c⟫ < 0}

theorem negative_meas (a b c : Space) : MeasurableSet (negative a b c) := by
  have h (v : Space) : MeasurableSet {u : Space | ⟪u,v⟫ < 0} := by
    apply IsOpen.measurableSet; apply isOpen_lt <;> fun_prop
  exact (h a).inter ((h b).inter (h c))

theorem partition (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    2*angular.real (negative a b c) + angular.real (lune a b) +
      angular.real (lune b c) + angular.real (lune c a) = 1 := by
  let N := negative a b c
  let P := Neg.neg ⁻¹' N
  have hh : N ∪ P ∪ lune a b ∪ lune b c ∪ lune c a =ᵐ[angular] Set.univ := by
    filter_upwards [nontie ha,nontie hb,nontie hc] with u h₁ h₂ h₃
    simp only [N,P,negative,lune,Set.mem_union,Set.mem_preimage,inner_neg_left,
      Set.mem_ofPred_eq,Set.mem_univ,iff_true,neg_lt_zero]
    rcases lt_or_gt_of_ne h₁ with h|h <;> rcases lt_or_gt_of_ne h₂ with k|k <;>
      rcases lt_or_gt_of_ne h₃ with l|l <;> tauto
  have hp : MeasurableSet P := measurable_neg (negative_meas a b c)
  have he := measureReal_congr hh
  rw [mass,measureReal_union _ (meas c a),measureReal_union _ (meas b c),
    measureReal_union _ (meas a b),measureReal_union _ hp,antipodal (negative_meas a b c)] at he
  · rw [two_mul]; exact he
  all_goals
    apply Set.disjoint_left.mpr
    intro u
    simp only [P,N,lune,negative,Set.mem_union,Set.mem_preimage,inner_neg_left,
      Set.mem_ofPred_eq,neg_lt_zero]
    grind

theorem polar_three (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    4*π*angular.real (zeros {a,b,c}) =
      2*π - (arccos ⟪a,b⟫ + arccos ⟪b,c⟫ + arccos ⟪c,a⟫) := by
  have he : {u : Space | projection {a,b,c} u = 0} =ᵐ[angular] negative a b c := by
    filter_upwards [nontie ha,nontie hb,nontie hc] with u h₁ h₂ h₃
    simp [negative,projection_zero,lt_iff_le_and_ne,h₁,h₂,h₃]
  rw [zeros,Set.inter_comm,restrict_unit,measureReal_congr he,
    ← lune_area ha hb,← lune_area hb hc,← lune_area hc ha]
  linarith only [congrArg (fun t => 2*π*t) (partition ha hb hc)]

theorem polar_subset (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h₁ : a ∈ V) (h₂ : b ∈ V) (h₃ : c ∈ V) :
    4*π*angular.real (zeros V) ≤
      2*π - (arccos ⟪a,b⟫ + arccos ⟪b,c⟫ + arccos ⟪c,a⟫) := by
  rw [← polar_three ha hb hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_
  intro u hu
  refine ⟨hu.1,projection_zero.mpr ?_⟩
  intro v hv
  apply projection_zero.mp hu.2
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> assumption

theorem two_components (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h₁ : a ∈ V) (h₂ : b ∈ V) (h₃ : c ∈ V)
    (hab : 46*π/180 ≤ arccos ⟪a,b⟫) (hbc : 132*π/180 ≤ arccos ⟪b,c⟫)
    (hca : 132*π/180 ≤ arccos ⟪c,a⟫) :
    4*π*angular.real (zeros V) ≤ 50*π/180 := by
  linarith only [polar_subset ha hb hc h₁ h₂ h₃,hab,hbc,hca]

end Liu.Link.Flux.Polar
