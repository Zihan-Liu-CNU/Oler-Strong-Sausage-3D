module

public import Packing.WallUncut

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology

/-! ## WallSite — Clipped one-site mass as exposed spherical area times the compensation factor -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


open Oler.Rays
open scoped Pointwise ENNReal

theorem ray_inside (hy : UnitSet Y) (hp : p ∈ Y) (hu : Walled Y V)
    (hx : x+p ∈ region Y {p}) (hn : x ≠ 0) :
    x+p ∈ hull V ↔ onSphere p R (direction x) ∈ hull V := by
  obtain ⟨hb,he⟩ := ray_forward hx (by simpa using hn)
  rw [add_sub_cancel_right] at he
  rw [mem_ball,dist_eq_norm,add_sub_cancel_right] at hb
  let z := onSphere p R (direction x)
  have hz : z ∈ clear Y p := he.2
  have hr := radial_room hy hp hz (div_pos (norm_pos_iff.mpr hn) Rpos) ((div_le_one Rpos).mpr hb.le)
  rw [show (‖x‖/R) • (z-p) = x by
    unfold z onSphere;rw [add_sub_cancel_right,smul_smul,div_mul_cancel₀ _ Rpos.ne',radial_id]] at hr
  have hf := clear_free hy hz
  have hh : z ∈ room Y z := mem_connectedComponentIn hf
  have hx' : x+p ∈ freeSpace Y := connectedComponentIn_subset _ _ hr
  constructor
  · intro h
    exact hu.bound h hx' (subset_closure (show z ∈ room Y (x+p) by
      unfold room;rw [← connectedComponentIn_eq hr];exact hh))
  exact fun h => hu.bound h hf (subset_closure hr)

theorem cut_one (hy : UnitSet Y) (hp : p ∈ Y) (hu : Walled Y V) :
    (fun x => x+p) ⁻¹' (region Y {p} ∩ hull V) =ᵐ[volume]
    R • (direction ⁻¹' directionsIn Y p (hull V) ∩ ball (0:Space) 1) := by
  have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff];simp
  filter_upwards [hn,one_ae hy hp] with x hx he
  change (x+p ∈ region Y {p} ∧ x+p ∈ hull V) ↔ _
  constructor
  · rintro ⟨hr,hu'⟩
    have hh := (ray_inside hy hp hu hr hx).mp hu'
    obtain ⟨y,⟨hy',hb⟩,rfl⟩ := he.mp hr
    rw [direction_smul _ Rpos] at hh
    exact ⟨y,⟨⟨hy',hh⟩,hb⟩,rfl⟩
  rintro ⟨y,⟨⟨hy',hh⟩,hb⟩,rfl⟩
  have hr := he.mpr ⟨y,⟨hy',hb⟩,rfl⟩
  refine ⟨hr,(ray_inside hy hp hu hr hx).mpr ?_⟩
  rw [direction_smul _ Rpos];exact hh

theorem cut_volume (hy : UnitSet Y) (hp : p ∈ Y) (hu : Walled Y V) :
    volume.real (region Y {p} ∩ hull V) = R*(surface Y).real (sphere p R ∩ hull V)/3 := by
  have he := measure_congr (cut_one hy hp hu)
  have hm : MeasurableSet (directionsIn Y p (hull V)) := (sky_meas ..).inter
    ((show Continuous (onSphere p R) by unfold onSphere;fun_prop).measurable (hull_meas V))
  rw [measure_preimage_add_right,Measure.addHaar_smul_of_nonneg _ Rpos.le,
    finrank_euclideanSpace_fin] at he
  rw [angular_piece hp (hull_meas V),angular_real hm,measureReal_def,he,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg Rpos.le _),measureReal_def]
  field_simp

theorem cut_score (hy : UnitSet Y) (hp : p ∈ Y) (hu : Walled Y V) :
    rho*volume.real (region Y {p} ∩ hull V) -
      (1+12*Oler.b)/(4*π) * (4*π*angular.real (directionsIn Y p (hull V))) =
      tau*(surface Y).real (sphere p R ∩ hull V) := by
  rw [cut_volume hy hp hu,tau,angular_piece hp (hull_meas V)]
  have hr := Rpos
  field_simp


theorem site_cut_fan (hy : UnitSet Y) (hp : p ∈ Y) (hu : Walled Y V) :
    germ p (region Y {p} ∩ hull V) =ᵐ[volume]
      direction ⁻¹' directionsIn Y p (hull V) ∩ ball (0:Space) 1 := by
  have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn,site_fan hy hp] with x hx hh
  constructor
  · rintro ⟨hb,t,ht,hr,hm⟩
    have h₁ := hh.mp ⟨hb,t,ht,hr⟩
    have h₂ := (ray_inside hy hp hu hr (smul_ne_zero ht.ne' hx)).mp hm
    rw [direction_smul _ ht] at h₂
    exact ⟨⟨h₁.1,h₂⟩,h₁.2⟩
  rintro ⟨⟨hd,hq⟩,hb⟩
  obtain ⟨hb,t,ht,hr⟩ := hh.mpr ⟨hd,hb⟩
  refine ⟨hb,t,ht,hr,(ray_inside hy hp hu hr (smul_ne_zero ht.ne' hx)).mpr ?_⟩
  rw [direction_smul _ ht]
  exact hq

theorem site_mass (hy : UnitSet Y) (hp : p ∈ Y) (hm : p ∈ V) (hu : Walled Y V) :
    sectorMass Y V ({p},none) = tau*(surface Y).real (sphere p R ∩ hull V) := by
  have h₁ : (∑ q ∈ V, sectorCoef Y V ({p},none) q) =
      (1+12*Oler.b)/(4*π)*corner Y V ({p},none) p := by
    rw [sum_eq_single_of_mem p hm]
    · have h : ∀ q ∈ V.erase p, side Y V ({p},none) p q * value p q = 0 := by
        intro q hq
        have hh : ¬ ({p,q} : Finset Space) ⊆ ({p} : Finset Space) := fun h =>
          (mem_erase.mp hq).1 (mem_singleton.mp (h (by simp)))
        rw [side,clipped,ite_eq_right hh];simp
      rw [sectorCoef,sum_eq_zero h,mul_zero,sub_zero]
    intro q _ hn
    have hf (x : Space) : side Y V ({p},none) q x = 0 := by
      have hh : ¬ ({q,x} : Finset Space) ⊆ ({p} : Finset Space) :=
        fun h => hn (mem_singleton.mp (h (mem_insert_self ..)))
      rw [side,clipped,ite_eq_right hh];simp
    simp [sectorCoef,hf,corner,clipped,hn]
  have h₂ : corner Y V ({p},none) p = 4*π*angular.real (directionsIn Y p (hull V)) := by
    have hm' : MeasurableSet (directionsIn Y p (hull V)) := (sky_meas ..).inter
      ((show Continuous (onSphere p R) by unfold onSphere;fun_prop).measurable (hull_meas _))
    rw [corner,clipped,ite_eq_left (show ({p} : Finset Space) ⊆ ({p},(none : Option Space)).1
      from Finset.Subset.refl _)]
    change 3 * volume.real (germ p (region Y {p} ∩ hull V)) = _
    rw [measureReal_congr (site_cut_fan hy hp hu),angular_real hm']
    field_simp
  rw [sectorMass,h₁,h₂]
  exact cut_score hy hp hu

end Liu.Fold.Chamber

/-! ## PairCone — Clipping a two-site cell by walls depends only on direction about the axis -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}

namespace Two
open Oler.Edge Oler.Power.Axial Oler.Slicing
open scoped Pointwise
variable {e : Edge} {t u' : ℝ} {d : Plane} {C₁ C₂ : Set Plane}


def mask (Q : Set Space) := {d : Plane | ∃ t : ℝ, 0 < t ∧ ∃ u : ℝ, loc (u,t • d) ∈ Q}

theorem mask_scale (ht : 0 < t) : t • d ∈ mask Q ↔ d ∈ mask Q := by
  constructor
  · rintro ⟨b,hb,u,h⟩
    exact ⟨b*t,mul_pos hb ht,u,by rwa [mul_smul]⟩
  rintro ⟨b,hb,u,h⟩
  exact ⟨b/t,div_pos hb ht,u,by rwa [smul_smul,div_mul_cancel₀ _ ht.ne']⟩

theorem on_axis (h₁ : L e ∈ Q) (h₂ : H e ∈ Q) (hc : Convex ℝ Q) (ht : |t| ≤ e.a) :
    loc (t,0) ∈ Q := by
  have ha := ap e
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have h := hc h₁ h₂ (div_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ 2*e.a))
    (div_nonneg (by linarith : 0 ≤ e.a+t) (by positivity : 0 ≤ 2*e.a)) (by field_simp;ring)
  rw [L,H,left,right,lm,lm,la,smul_zero,smul_zero,zero_add,show
    (e.a-t)/(2*e.a)* -e.a+(e.a+t)/(2*e.a)*e.a = t by field_simp;ring] at h
  exact h

theorem radial_in (h₁ : L e ∈ Q) (h₂ : H e ∈ Q) (hc : Convex ℝ Q)
    (hd : d ∈ mask Q) (u : ℝ) : ∃ r ∈ Set.Ioc (0:ℝ) 1, r • loc (u,d) ∈ Q := by
  obtain ⟨t,ht,v,hv⟩ := hd
  let f := fun b : ℝ => b*(t*u-v)/(1-b)
  have h : ContinuousAt f 0 := by unfold f;fun_prop (disch := norm_num)
  have hh : ∀ᶠ b in 𝓝[>] (0:ℝ), |f b| < e.a :=
    h.abs.continuousWithinAt.eventually (Iio_mem_nhds (show |f 0| < e.a by simpa [f] using ap e))
  have hl : ∀ᶠ b in 𝓝[>] (0:ℝ), b ∈ Set.Ioo 0 (min 1 (1/t)) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨b,⟨hb,hb'⟩,h₀⟩ := (hl.and hh).exists
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hb'
  have h' := hc hv (on_axis h₁ h₂ hc h₀.le) hb.le (sub_nonneg.mpr h₃.le) (by ring)
  rw [lm,lm,la,show b*v+(1-b)*f b = b*t*u by
    unfold f;rw [mul_div_cancel₀ _ (sub_pos.mpr h₃).ne'];ring,smul_zero,add_zero,smul_smul] at h'
  exact ⟨b*t,⟨mul_pos hb ht,((lt_div_iff₀ ht).mp h₄).le⟩,by rwa [lm]⟩

theorem off_line (hd : d ≠ 0) (u : ℝ) :
    loc (u,d) ∉ convexHull ℝ (↑({L e,H e} : Finset Space) : Set Space) := by
  rw [coe_insert,coe_singleton,convexHull_pair]
  rintro ⟨b,c,_,_,_,he⟩
  rw [L,H,left,right,lm,lm,la,smul_zero,smul_zero,add_zero] at he
  exact hd (congrArg Prod.snd (Power.loc_inj he)).symm

structure Section (e : Edge) (Y V : Finset Space) : Prop where
  g : Good e Y
  w : Walled Y V
  l : L e ∈ hull V
  h : H e ∈ hull V

theorem Section.cut (a : Section e Y V) (hd : d ≠ 0) (hx : loc (u',d) ∈ K e Y) :
    loc (u',d) ∈ hull V ↔ d ∈ mask (hull V) := by
  refine ⟨fun h => ⟨1,zero_lt_one,u',by rwa [one_smul]⟩,?_⟩
  intro h
  obtain ⟨r,hr,hr'⟩ := radial_in a.l a.h (convex_convexHull ..) h u'
  let f := fun i : ℝ => i • loc (u',d)
  have hf : f '' Set.Ioc (0:ℝ) 1 ⊆ freeSpace Y := by
    rintro _ ⟨i,⟨hi,hi'⟩,rfl⟩
    have hh : f i ∈ K e Y := by
      rcases hi'.eq_or_lt with he|he
      · simpa [f,he] using hx
      have ho := center_in (L e) (H e)
      rw [origin] at ho
      have he' := a.g.pair.stable a.g.unit ho _ hx i hi he
      simpa [f,body,two] using he'
    apply free_iff.mpr
    intro S hs hs'
    have hm := (hs.region a.g.unit hs' hh).2
    unfold f at hm
    rw [lm] at hm
    exact off_line (smul_ne_zero hi.ne' hd) _ hm
  have hp : IsPreconnected (f '' Set.Ioc 0 1) := isPreconnected_Ioc.image _
    (show Continuous f by unfold f;fun_prop).continuousOn
  have hm : f r ∈ f '' Set.Ioc 0 1 := Set.mem_image_of_mem _ hr
  have hx' : loc (u',d) ∈ f '' Set.Ioc 0 1 := ⟨1,⟨zero_lt_one,le_rfl⟩,by simp [f]⟩
  exact a.w.bound hr' (hf hm) (subset_closure (hp.subset_connectedComponentIn hm hf hx'))


theorem Section.cut_germ (a : Section e Y V) (hd : d ≠ 0) (b : ℝ) :
    loc (u',d) ∈ germ (loc (b,0)) (K e Y ∩ hull V) ↔
      loc (u',d) ∈ germ (loc (b,0)) (K e Y) ∧ d ∈ mask (hull V) := by
  constructor
  · rintro ⟨hn,t,ht,hx,hh⟩
    refine ⟨⟨hn,t,ht,hx⟩,?_⟩
    rw [lm,la,add_zero] at hx hh
    exact (mask_scale ht).mp ((a.cut (smul_ne_zero ht.ne' hd) hx).mp hh)
  rintro ⟨⟨hn,t,ht,hx⟩,hm⟩
  refine ⟨hn,t,ht,hx,?_⟩
  rw [lm,la,add_zero] at hx ⊢
  exact (a.cut (smul_ne_zero ht.ne' hd) hx).mpr ((mask_scale ht).mpr hm)

end Two
end Liu.Fold.Chamber

/-! ## PairRatio — Directional clipping preserves the same fraction on each disk slice -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}

namespace Two
open Oler.Edge Oler.Power.Axial Oler.Slicing
open scoped Pointwise
variable {e : Edge} {t u' : ℝ} {d : Plane} {C₁ C₂ : Set Plane}


def ratio (e : Edge) (Y V : Finset Space) :=
  volume.real ((C e Y ∩ mask (hull V)) ∩ ball 0 1) / N e Y

theorem ratio_nn (e : Edge) (Y V : Finset Space) : 0 ≤ ratio e Y V :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem scale_mask (e : Edge) (Y V : Finset Space) (r : ℝ) :
    volume.real ((C e Y ∩ mask (hull V)) ∩ ball 0 r) =
      ratio e Y V * volume.real (C e Y ∩ ball 0 r) := by
  by_cases hr : 0 < r
  · have he : (C e Y ∩ mask (hull V)) ∩ ball 0 r =
        r • ((C e Y ∩ mask (hull V)) ∩ ball 0 1) := by
      ext y
      constructor
      · rintro ⟨⟨hc,hm⟩,hb⟩
        refine ⟨r⁻¹ • y,⟨⟨(scaled (inv_pos.mpr hr)).mpr hc,(mask_scale (inv_pos.mpr hr)).mpr hm⟩,
          ?_⟩,smul_inv_smul₀ hr.ne' y⟩
        rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
          inv_mul_lt_iff₀ hr,mul_one]
        rwa [mem_ball,dist_zero_right] at hb
      rintro ⟨w,⟨⟨hc,hm⟩,hb⟩,rfl⟩
      refine ⟨⟨(scaled hr).mpr hc,(mask_scale hr).mpr hm⟩,?_⟩
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      rw [mem_ball,dist_zero_right] at hb
      exact (mul_lt_mul_of_pos_left hb hr).trans_eq (mul_one _)
    have hn : volume.real ((C e Y ∩ mask (hull V)) ∩ ball 0 1) = ratio e Y V * N e Y := by
      by_cases h : N e Y = 0
      · rw [h,mul_zero]
        exact le_antisymm ((measureReal_mono (show (C e Y ∩ mask (hull V)) ∩ ball 0 1 ⊆
          C e Y ∩ ball 0 1 from fun _ hh => ⟨hh.1.1,hh.2⟩)
          (measure_ne_top_of_subset Set.inter_subset_right measure_ball_lt_top.ne)).trans_eq h)
          measureReal_nonneg
      rw [ratio,div_mul_cancel₀ _ h]
    rw [cone_disk e Y hr.le,he,measureReal_def,Measure.addHaar_smul_of_nonneg _ hr.le,
      finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _),
      ← measureReal_def,hn]
    ring
  simp [ball_eq_empty.mpr (le_of_not_gt hr)]

def Profile (e : Edge) (Y : Finset Space) (A : Set Space) :=
  ∀ u : ℝ, ∃ r : ℝ, ∀ y : Plane, y ≠ 0 → ‖y‖ ≠ r →
    (loc (u,y) ∈ A ↔ y ∈ C e Y ∧ ‖y‖ < r)

theorem integrate_mask {A B : Set Space} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h₁ : volume A ≠ ⊤) (h₂ : volume B ≠ ⊤) (hf : Profile e Y A)
    (h : ∀ u (y : Plane), y ≠ 0 → (loc (u,y) ∈ B ↔ loc (u,y) ∈ A ∧ y ∈ mask (hull V))) :
    volume.real B = ratio e Y V * volume.real A := by
  have he : ∀ u, area B u = ratio e Y V * area A u := by
    intro u
    obtain ⟨r,hr⟩ := hf u
    have hn : ∀ᵐ y : Plane ∂volume, y ∉ sphere (0:Plane) r := by
      rw [ae_iff];simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0:Plane) r
    have hh : slice A u =ᵐ[volume] C e Y ∩ ball 0 r := by
      filter_upwards [nz,hn] with y hy hh
      rw [mem_sphere,dist_zero_right] at hh
      change loc (u,y) ∈ A ↔ _
      rw [hr y hy hh,Set.mem_inter_iff,mem_ball,dist_zero_right]
    have hi : slice B u =ᵐ[volume] (C e Y ∩ mask (hull V)) ∩ ball 0 r := by
      filter_upwards [hh,nz] with y hy hn
      change loc (u,y) ∈ B ↔ _
      change loc (u,y) ∈ A ↔ _ at hy
      rw [h u y hn,hy]
      simp only [Set.mem_inter_iff];tauto
    rw [area,area,measureReal_congr hh,measureReal_congr hi,scale_mask]
  rw [← (integrate hb h₂).2,← (integrate ha h₁).2,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall he)

end Two
end Liu.Fold.Chamber

/-! ## PairProfile — A common angular fraction for the edge cell and tangent cones at its endpoints and midpoint -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}

namespace Two
open Oler.Edge Oler.Power.Axial Oler.Slicing
open scoped Pointwise
variable {e : Edge} {t u' : ℝ} {d : Plane} {C₁ C₂ : Set Plane}


theorem body_profile (g : Good e Y) : Profile e Y (K e Y) := by
  intro u
  refine ⟨e.m*(1-|u|/e.a),?_⟩
  intro y hy _
  rw [mem_K g hy,mul_comm e.m,← div_lt_iff₀ e.mpos,lt_sub_iff_add_lt,add_comm (‖y‖/e.m)]

theorem sqrt_bound {x u : ℝ} (hx : 0 < x) : u^2+x^2 ≤ 1 ↔ x ≤ √(1-u^2) := by
  by_cases h : 0 ≤ 1-u^2
  · rw [le_sqrt hx.le h];constructor <;> intro <;> linarith
  rw [sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
  exact iff_of_false (by nlinarith) (not_le.mpr hx)

theorem mid_profile (g : Good e Y) : Profile e Y (germ 0 (K e Y)) := by
  intro u
  refine ⟨√(1-u^2),?_⟩
  intro y hy hh
  rw [mem_mid g hy,sqrt_bound (norm_pos_iff.mpr hy),and_comm,lt_iff_le_and_ne,and_iff_left hh]

theorem low_profile (g : Good e Y) : Profile e Y (germ (L e) (K e Y)) := by
  intro u
  refine ⟨min (√(1-u^2)) (e.m/e.a*u),?_⟩
  intro y hy hn
  rw [mem_end g hy,sqrt_bound (norm_pos_iff.mpr hy)]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩;exact ⟨h₂,(le_min h₁ h₃.le).lt_of_ne hn⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨(lt_min_iff.mp h₂).1.le,h₁,(lt_min_iff.mp h₂).2⟩

theorem high_profile (g : Good e Y) : Profile e Y (germ (H e) (K e Y)) := by
  intro u
  obtain ⟨r,h⟩ := low_profile g (-u)
  refine ⟨r,fun y hy hn => ?_⟩
  rw [← h y hy hn]
  have hm : ‖loc (u,y)‖ = ‖loc (-u,y)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Rays.loc_norm,Rays.loc_norm,neg_sq]
  simp only [germ,Set.mem_ofPred_eq,hm]
  refine and_congr_right fun _ => exists_congr fun t => and_congr_right fun ht => ?_
  rw [lm,lm,H,L,left,right,la,la,add_zero,mem_K g (smul_ne_zero ht.ne' hy),
    mem_K g (smul_ne_zero ht.ne' hy),show t*(-u)+ -e.a = -(t*u+e.a) by ring,abs_neg]

theorem Section.vol (a : Section e Y V) :
    volume.real (K e Y ∩ hull V) = ratio e Y V * volume.real (K e Y) := by
  have hm := region_measurable a.g.unit {L e,H e}
  have hf := Power.region_finite Y {L e,H e}
  apply integrate_mask hm (hm.inter (hull_meas _)) hf
    (measure_ne_top_of_subset Set.inter_subset_left hf) (body_profile a.g)
  intro u y hy
  exact and_congr_right fun h => a.cut hy h

theorem Section.angle (a : Section e Y V)
    (hp : p = L e ∨ p = H e ∨ p = avg {L e,H e}) :
    volume.real (germ p (K e Y ∩ hull V)) =
      ratio e Y V * volume.real (germ p (K e Y)) := by
  have hc : p ∈ convexHull ℝ ((↑({L e,H e} : Finset Space)) : Set Space) := by
    rcases hp with rfl|rfl|rfl
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    exact center_in _ _
  have hx : p ∈ hull V := convexHull_min (show (↑({L e,H e} : Finset Space) : Set Space) ⊆
    hull V by
      rw [coe_insert,coe_singleton];exact Set.insert_subset a.l (Set.singleton_subset_iff.mpr a.h)) (convex_convexHull ..) hc
  have hs : Stable p (K e Y) := a.g.pair.stable a.g.unit hc
  have hs' : Stable p (K e Y ∩ hull V) := fun x hx' t ht ht' =>
    ⟨hs x hx'.1 t ht ht',stable_convex hx (convex_convexHull ..) x hx'.2 t ht ht'⟩
  have hm := region_measurable a.g.unit {L e,H e}
  apply integrate_mask (hs.measurable hm) (hs'.measurable (hm.inter (hull_meas V)))
    (germ_finite _ _) (germ_finite _ _)
  · rcases hp with rfl|rfl|rfl
    · exact low_profile a.g
    · exact high_profile a.g
    rw [origin];exact mid_profile a.g
  intro u y hy
  rcases hp with rfl|rfl|rfl
  · exact a.cut_germ hy (-e.a)
  · exact a.cut_germ hy e.a
  rw [origin,← Rays.loc_zero]
  exact a.cut_germ hy 0

end Two
end Liu.Fold.Chamber

/-! ## PairAlign — Rigid motions preserve walls and clipping fractions for two-site cells -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}

namespace Two
open Oler.Edge Oler.Power.Axial Oler.Slicing
open scoped Pointwise
variable {e : Edge} {t u' : ℝ} {d : Plane} {C₁ C₂ : Set Plane}


variable (f : Space ≃ᵢ Space)

theorem hull_image (V : Finset Space) : hull (V.image f) = f '' hull V := by
  rw [hull,coe_image,hull]
  exact (f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _).symm

theorem walled_image (hw : Walled Y V) : Walled (Y.image f) (V.image f) := by
  intro x hx
  have he : f '' frontier (hull V) = frontier (f '' hull V) :=
    f.toHomeomorph.image_frontier _
  rw [hull_image,← he] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨S,hs,hh⟩ := hw _ hx
  refine ⟨S.image f,⟨image_mono _ hs.1,?_,?_⟩,by rw [hull_image];exact Set.mem_image_of_mem _ hh⟩
  · rw [card_image_of_injective _ f.injective,hs.2.1]
  intro p hp q hq hn
  obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
  obtain ⟨q,hq₁,rfl⟩ := mem_image.mp hq
  rw [map_sq]
  exact hs.2.2 _ hp₁ _ hq₁ (fun h => hn (congrArg f h))

theorem iso_vol (h : f ⁻¹' U = Q) : volume.real U = volume.real Q := by
  rw [measureReal_def,← (vol_iso f).measure_preimage_emb f.toHomeomorph.measurableEmbedding,h]
  rfl

theorem iso_angle (h : f ⁻¹' U = Q) (p : Space) :
    volume.real (germ (f p) U) = volume.real (germ p Q) := by
  have he : lin f ⁻¹' germ (f p) U = germ p Q := by
    ext x
    have hh : ∀ y, f y ∈ U ↔ y ∈ Q := fun y => Set.ext_iff.mp h y
    simp only [germ,Set.mem_preimage,Set.mem_ofPred_eq,lin_add,hh,(lin f).norm_map]
  rw [measureReal_def,← (lin f).measurePreserving.measure_preimage_emb
    (lin f).toHomeomorph.measurableEmbedding,he]
  rfl

theorem pair_ratio (hy : UnitSet Y) (hw : Walled Y V) (hp : p ∈ V) (hq : q ∈ V)
    (hn : p ≠ q) (hk : Valid Y (two p q)) :
    ∃ c : ℝ, 0 ≤ c ∧
      volume.real (body Y (two p q) ∩ hull V) = c*volume.real (body Y (two p q)) ∧
      ∀ x, x = p ∨ x = q ∨ x = avg {p,q} →
        volume.real (germ x (body Y (two p q) ∩ hull V)) = c*volume.real (germ x (body Y (two p q))) := by
  have h₁ : p ∈ (two p q).1 := by simp [two]
  have h₂ : q ∈ (two p q).1 := by simp [two]
  obtain ⟨D⟩ := wheel_exists hy (hk.data.1 h₁) (hk.data.1 h₂) hn (hk.data.2.2.2 _ h₁ _ h₂ hn)
  let g := align D.F
  let X := Y.image g
  let W := V.image g
  let e := D.F.e
  have hg : act g (two p q) = two (L e) (H e) := by
    simp [act,two,g,align_left,align_right,L,H,e]
  have h₃ : g p = L e := align_left D.F
  have h₄ : g q = H e := align_right D.F
  have a : Section e X W :=
    ⟨⟨Circular.unit_image hy g,hg ▸ hk.iso g⟩,walled_image g hw,
      subset_convexHull ℝ _ (mem_image.mpr ⟨p,hp,h₃⟩),
      subset_convexHull ℝ _ (mem_image.mpr ⟨q,hq,h₄⟩)⟩
  have he : g ⁻¹' K e X = body Y (two p q) := by
    have h := hk.body_back g hy
    rw [hg] at h;exact h
  have he' : g ⁻¹' (K e X ∩ hull W) = body Y (two p q) ∩ hull V := by
    rw [Set.preimage_inter,he,show hull W = _ from hull_image g V,
      Set.preimage_image_eq _ g.injective]
  refine ⟨ratio e X W,ratio_nn ..,?_,?_⟩
  · rw [← iso_vol g he',← iso_vol g he,a.vol]
  intro x hx
  rw [← iso_angle g he',← iso_angle g he]
  apply a.angle
  rcases hx with rfl|rfl|rfl
  · exact Or.inl h₃
  · exact Or.inr (Or.inl h₄)
  exact Or.inr (Or.inr (by rw [← h₃,← h₄,avg_iso]))

end Two
end Liu.Fold.Chamber

/-! ## PairMass — Mass of a two-site piece as a nonnegative multiple of whole-cell mass -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


theorem pair_mass (hy : UnitSet Y) (hs : V ⊆ Y) (hw : Walled Y V)
    (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q) (hk : Valid Y (two p q)) :
    ∃ c : ℝ, 0 ≤ c ∧
      volume.real (body Y (two p q) ∩ hull V) = c*volume.real (body Y (two p q)) ∧
      sectorMass Y V (two p q) = c*score Y (two p q) := by
  obtain ⟨c,hc,hv,ha⟩ := Two.pair_ratio hy hw hp hq hn hk
  let k := two p q
  have hsub : k.1 ⊆ V := insert_subset hp (singleton_subset_iff.mpr hq)
  have h₁ : ∀ a, corner Y V k a = c*omega Y k a := by
    intro a
    rw [corner,omega,clipped,fan]
    split_ifs with h
    · have he : a = p ∨ a = q := by simpa [k,two] using h
      rw [ha _ (he.imp_right Or.inl)];ring
    simp
  have h₂ : ∀ a b, a ≠ b → side Y V k a b = c*theta Y k a b := by
    intro a b hn'
    rw [side,theta,clipped,fan]
    split_ifs with h
    · have he : ({a,b} : Finset Space) = {p,q} :=
        eq_of_subset_of_card_le h (by rw [card_pair hn',card_pair hn])
      rw [ha _ (Or.inr (Or.inr (congrArg avg he)))];ring
    simp
  have h₃ : ∀ a ∈ V, sectorCoef Y V k a = c*co Y k a := by
    intro a _
    have hh : ∑ b ∈ V.erase a, side Y V k a b * value a b =
        c * ∑ b ∈ Y.erase a, theta Y k a b * value a b := by
      rw [mul_sum]
      calc
        _ = ∑ b ∈ V.erase a, c * (theta Y k a b * value a b) :=
          sum_congr rfl fun b hb => by rw [h₂ _ _ (mem_erase.mp hb).1.symm,mul_assoc]
        _ = _ := by
          refine sum_subset (erase_subset_erase a hs) ?_
          intro b hb he
          have hh : b ∉ k.1 := fun h => he (mem_erase.mpr ⟨(mem_erase.mp hb).1,hsub h⟩)
          rw [theta_symm,theta_zero Y hh,zero_mul,mul_zero]
    rw [sectorCoef,h₁,hh,co];ring
  refine ⟨c,hc,hv,?_⟩
  have he : ∑ a ∈ V, sectorCoef Y V k a = c*∑ a ∈ k.1, co Y k a := by
    rw [sum_congr rfl h₃,← mul_sum,← sum_subset hsub (fun a _ h => co_zero Y h)]
  change rho*volume.real (body Y (two p q) ∩ hull V) - ∑ a ∈ V, sectorCoef Y V k a =
    c*(rho*volume.real (body Y (two p q)) - ∑ a ∈ k.1, co Y k a)
  rw [he,hv];ring

theorem Model.sector_nonnegative (D : Model V) (hy : UnitSet Y) (hs : V ⊆ Y) (hw : Walled Y V)
    (hl : (mesh Y hy).Laws) (hk : k ∈ chamberKeys Y V) : 0 ≤ sectorMass Y V k := by
  by_cases hn : 3 ≤ k.1.card
  · exact D.large_nn hy hs hw hl hk hn
  obtain ⟨hk,hv⟩ := mem_filter.mp hk
  have h := (mem_keys hy).mp hk
  have h₀ := card_pos.mpr h.data.2.1
  rcases (show k.1.card = 1 ∨ k.1.card = 2 by omega) with hc|hc
  · obtain ⟨p,he⟩ := card_eq_one.mp hc
    have hp : p ∈ V := hv (by simp [he])
    rw [h.single he,site_mass hy (hs hp) hp hw]
    exact mul_nonneg (by linarith [tau_lower]) measureReal_nonneg
  obtain ⟨p,q,hn',he⟩ := card_eq_two.mp hc
  have he' : k = two p q := by
    rcases k with ⟨s,_|w⟩
    · exact congrArg (fun t => (t,none)) he
    have h₁ : 3 ≤ s.card := (Cell.data h).2.1
    exact (hn h₁).elim
  have hn'': 0 ≤ score Y k := by
    obtain ⟨i,rfl⟩ := h.index hy
    have hh := hl.cells i
    have hf : ¬ ((mesh Y hy).crit i).Nonempty := D.no_critical _ hv
    rw [ite_eq_right hf,score_eq] at hh
    exact (mul_nonneg (by linarith [tau_lower] : 0 ≤ tau)
      ((mesh Y hy).exposed.nonneg i MeasurableSet.univ)).trans hh
  have hp : p ∈ V := hv (by simp [he])
  have hq : q ∈ V := hv (by simp [he])
  subst k
  obtain ⟨c,hc',_,he⟩ := pair_mass hy hs hw hp hq hn' h
  rw [he];exact mul_nonneg hc' hn''

theorem Model.actual_nonnegative (D : Model V) (hy : UnitSet Y)
    (hs : V ⊆ Y) (hw : Walled Y V) (hl : (mesh Y hy).Laws) : 0 ≤ actualMass V := by
  rw [D.geometric_mass hy hs hw]
  exact add_nonneg (mul_nonneg (by linarith [rho_bounds.1]) measureReal_nonneg)
    (sum_nonneg fun _ hk => D.sector_nonnegative hy hs hw hl hk)

end Liu.Fold.Chamber

/-! ## WallRooms — Selecting model chambers from the wall complement with disjoint interiors -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


/-- The finite configuration determines each chamber. Its interior is wall-free and its boundary is covered by walls. -/
def modelRooms (Y : Finset Space) : Finset (Finset Space) :=
  Y.powerset.filter fun V => Nonempty (Model V) ∧ Walled Y V ∧
    (interior (hull V)).Nonempty ∧ interior (hull V) ⊆ freeSpace Y

theorem room_data (hv : V ∈ modelRooms Y) :
    V ⊆ Y ∧ Nonempty (Model V) ∧ Walled Y V ∧
      (interior (hull V)).Nonempty ∧ interior (hull V) ⊆ freeSpace Y :=
  ⟨mem_powerset.mp (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩

theorem room_closed (hv : V ∈ modelRooms Y) (hx : x ∈ interior (hull V)) :
    closure (room Y x) = hull V := by
  obtain ⟨_,_,hw,hi,hf⟩ := room_data hv
  have hc : Convex ℝ (hull V) := convex_convexHull ..
  refine Set.Subset.antisymm (hw.bound (interior_subset hx) (hf hx)) ?_
  have hh : interior (hull V) ⊆ room Y x :=
    hc.interior.isPreconnected.subset_connectedComponentIn hx hf
  have ht := closure_mono hh
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi] at ht
  exact subset_closure.trans ht

theorem interiors (hy : UnitSet Y) (hv : V ∈ modelRooms Y) (ht : T ∈ modelRooms Y) (hn : V ≠ T) :
    Disjoint (interior (hull V)) (interior (hull T)) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have he := (room_closed hv hx).symm.trans (room_closed ht hx')
  obtain ⟨hs,⟨D⟩,_⟩ := room_data hv
  obtain ⟨hu,⟨E⟩,_⟩ := room_data ht
  apply hn
  exact Finset.Subset.antisymm
    (fun _ hp => E.no_extra hy hu (hs hp) (he ▸ (show _ ∈ hull V from subset_convexHull ℝ _ hp)))
    (fun _ hp => D.no_extra hy hs (hu hp) (he.symm ▸ (show _ ∈ hull T from subset_convexHull ℝ _ hp)))

theorem hull_ae (V : Finset Space) : hull V =ᵐ[volume] interior (hull V) := by
  have h : Convex ℝ (hull V) := convex_convexHull ..
  have hf : ∀ᵐ x ∂volume, x ∉ frontier (hull V) := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using h.addHaar_frontier volume
  filter_upwards [hf] with x hx
  exact ⟨fun hh => by_contra fun hn => hx ⟨subset_closure hh,hn⟩,fun hh => interior_subset hh⟩

theorem room_disjoint (hy : UnitSet Y) (hv : V ∈ modelRooms Y) (ht : T ∈ modelRooms Y) (hn : V ≠ T) :
    AEDisjoint volume (hull V) (hull T) := by
  rw [AEDisjoint]
  have he : hull V ∩ hull T =ᵐ[volume] ∅ := by
    filter_upwards [hull_ae V,hull_ae T] with x h₁ h₂
    exact iff_of_false (fun h => Set.disjoint_left.mp (interiors hy hv ht hn)
      (h₁.mp h.1) (h₂.mp h.2)) (Set.notMem_empty _)
  rw [measure_congr he,measure_empty]

theorem modelRooms_nn (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hy : UnitSet Y) (hv : V ∈ modelRooms Y) : 0 ≤ actualMass V := by
  obtain ⟨h,⟨D⟩,he,_⟩ := room_data hv
  exact D.actual_nonnegative hy h he (Link.mesh_laws hw hs hy)

end Liu.Fold.Chamber
