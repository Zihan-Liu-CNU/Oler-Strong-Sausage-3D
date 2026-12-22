module

public import Packing.LimitCriterion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## ShapeShrink — An explicit contraction into the intersection of two hulls under vertex perturbation -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open scoped Pointwise
variable {V T : Finset Space}
def Approx (U D : Set Space) (e : ℝ) := ∀ p ∈ U, ∃ q ∈ D, dist p q ≤ e

theorem hull_approx (h : ∀ p ∈ V, ∃ q ∈ T, dist p q ≤ e) :
    Approx (hull V) (hull T) e := by
  have hc : Convex ℝ (hull T + closedBall (0:Space) e) :=
    (convex_convexHull ℝ (T : Set Space)).add (convex_closedBall ..)
  have hs : hull V ⊆ hull T + closedBall (0:Space) e := by
    refine convexHull_min ?_ hc
    intro p hp
    obtain ⟨q,hq,hd⟩ := h p hp
    exact ⟨q,subset_convexHull ℝ (T : Set Space) hq,p-q,
      by rwa [mem_closedBall,dist_zero_right,← dist_eq_norm],by abel⟩
  intro p hp
  obtain ⟨q,hq,d,hd,rfl⟩ := hs hp
  exact ⟨q,hq,by rwa [dist_eq_norm,add_sub_cancel_left,← dist_zero_right]⟩

theorem move_inside (hc : Convex ℝ D) (hi : closedBall z r ⊆ D)
    (ht : 0 < t) (ht' : t ≤ 1) (hq : q ∈ D)
    (hd : dist p q ≤ t*r) : (1-t) • p + t • z ∈ D := by
  let v := ((1-t)/t) • (p-q) + z
  have hv : v ∈ D := by
    apply hi
    rw [mem_closedBall,dist_eq_norm,show v-z = _ from add_sub_cancel_right _ _,
      norm_smul,Real.norm_of_nonneg (div_nonneg (by linarith) ht.le),← dist_eq_norm,
      div_mul_eq_mul_div,div_le_iff₀ ht]
    linarith [mul_nonneg ht.le (dist_nonneg (x := p) (y := q))]
  have he : (1-t) • q + t • v = (1-t) • p + t • z := by
    unfold v
    rw [smul_add,smul_smul,mul_div_cancel₀ _ ht.ne',smul_sub]
    abel
  rw [← he]
  exact hc hq hv (by linarith) ht.le (by ring)

theorem shrink (hU : Convex ℝ U) (hD : Convex ℝ D) (hu : z ∈ U)
    (hi : closedBall z r ⊆ D) (ht : 0 < t) (ht' : t ≤ 1) (ha : Approx U D (t*r)) :
    (1-t) • U ⊆ (fun x => x + t • z) ⁻¹' (U ∩ D) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨q,hq,hd⟩ := ha _ hp
  exact ⟨hU hp hu (by linarith) ht.le (by ring),move_inside hD hi ht ht' hq hd⟩

end Liu.Fold.Align

/-! ## ShapeVolume — Linear control of convex volume changes on arbitrary cuts -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open scoped Pointwise
variable {V T : Finset Space}

theorem cut_volume (hU : Convex ℝ U) (hD : Convex ℝ D)
    (hu : z ∈ U) (hi : closedBall z r ⊆ D) (ht : 0 < t) (ht' : t ≤ 1)
    (ha : Approx U D (t*r)) (hm : MeasurableSet D) (hf : volume U ≠ ⊤) (hg : volume D ≠ ⊤)
    (F : Set Space) :
    volume.real (F ∩ U) - volume.real (F ∩ D) ≤ 3*t*volume.real U := by
  have hb : volume ((fun x => x + t • z) ⁻¹' (U ∩ D)) ≠ ⊤ := by
    rw [measure_preimage_add_right]
    exact measure_ne_top_of_subset Set.inter_subset_left hf
  have hh := measureReal_mono (shrink hU hD hu hi ht ht' ha) hb
  have hn : 0 ≤ 1-t := by linarith
  rw [measureReal_def,measureReal_def,measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg _ hn,finrank_euclideanSpace_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hn _)] at hh
  change (1-t)^3*volume.real U ≤ volume.real (U ∩ D) at hh
  have hc : 1-3*t ≤ (1-t)^3 := by nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 3-t by linarith)]
  have h₁ := measureReal_sdiff_add_inter hm hf
  have h₂ := measureReal_sdiff_add_inter hm (measure_ne_top_of_subset
    (show F ∩ U ⊆ U from Set.inter_subset_right) hf)
  have h₃ := measureReal_mono (show (F ∩ U) ∩ D ⊆ F ∩ D from
    fun _ h => ⟨h.1.1,h.2⟩) (measure_ne_top_of_subset Set.inter_subset_right hg)
  have h₄ := measureReal_mono (show (F ∩ U) \ D ⊆ U \ D from
    fun _ h => ⟨h.1.2,h.2⟩) (measure_ne_top_of_subset Set.sdiff_subset hf)
  linarith only [h₁,h₂,h₃,h₄,hh,mul_le_mul_of_nonneg_right hc (measureReal_nonneg (μ := volume) (s := U))]

theorem hull_volume (hi : closedBall z r ⊆ hull V) (hj : closedBall z r ⊆ hull T)
    (hr : 0 < r) (he : 0 < e) (hu : e ≤ r)
    (ha : ∀ p ∈ V, ∃ q ∈ T, dist p q ≤ e) (hb : ∀ q ∈ T, ∃ p ∈ V, dist q p ≤ e)
    (F : Set Space) :
    |volume.real (F ∩ hull V) - volume.real (F ∩ hull T)| ≤
      3*(e/r)*max (volume.real (hull V)) (volume.real (hull T)) := by
  have hp : 0 < e/r := by positivity
  have ht : e/r ≤ 1 := (div_le_one hr).mpr hu
  have h₁ := hull_approx ha
  have h₂ := hull_approx hb
  rw [← div_mul_cancel₀ e hr.ne'] at h₁ h₂
  have hh : 0 ≤ 3*(e/r) := by positivity
  exact abs_sub_le_iff.mpr ⟨(cut_volume (convex_convexHull ..) (convex_convexHull ..)
    (hi (mem_closedBall_self hr.le)) hj hp ht h₁ (hull_meas T) (hull_finite V) (hull_finite T) F).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) hh),
    (cut_volume (convex_convexHull ..) (convex_convexHull ..)
    (hj (mem_closedBall_self hr.le)) hi hp ht h₂ (hull_meas V) (hull_finite T) (hull_finite V) F).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) hh)⟩

end Liu.Fold.Align

/-! ## ShapeCone — Volume comparison of cones at vertices and edge midpoints using a common truncation -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open scoped Pointwise
variable {V T : Finset Space}

open Oler.Power

structure Section (V : Finset Space) (p : Space) (s r : ℝ) : Prop where
  extend : ∀ x ∈ germ p (hull V), s • x + p ∈ hull V
  inner : ∃ z, ‖z‖ ≤ 1 ∧ closedBall (s • z + p) r ⊆ hull V

theorem germ_shrink (hv : Section V p s r) (ht : Section T q s r)
    (hs : 0 < s) (ha : Approx (hull V) (hull T) e)
    (hd : dist p q ≤ e) (h₀ : 0 < t) (h₁ : t ≤ 1) (he : 2*e ≤ t*r) :
    ∃ z : Space, (1-t) • germ p (hull V) ⊆ (fun x => x+z) ⁻¹' germ q (hull T) := by
  obtain ⟨z,hz,hi⟩ := ht.inner
  refine ⟨t • z,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨b,hb,hb'⟩ := ha _ (hv.extend _ hx)
  have hq : dist (s • x + q) b ≤ t*r := by
    have hu := dist_triangle (s • x + q) (s • x + p) b
    rw [dist_add_left,dist_comm q p] at hu
    linarith
  refine ⟨?_,s,hs,?_⟩
  · have hh := (convex_closedBall (0:Space) 1)
      (show x ∈ closedBall (0:Space) 1 by rw [mem_closedBall,dist_zero_right];exact hx.1)
      (show z ∈ closedBall (0:Space) 1 by rwa [mem_closedBall,dist_zero_right])
      (sub_nonneg.mpr h₁) h₀.le (by ring)
    rwa [mem_closedBall,dist_zero_right] at hh
  have hh := move_inside (convex_convexHull ..) hi h₀ h₁ hb hq
  have eq : s • ((1-t) • x + t • z) + q = (1-t) • (s • x + q) + t • (s • z + q) := by
    module
  rwa [eq]

theorem germ_loss (hv : Section V p s r) (ht : Section T q s r)
    (hs : 0 < s) (ha : Approx (hull V) (hull T) e) (hd : dist p q ≤ e)
    (h₀ : 0 < t) (h₁ : t ≤ 1) (he : 2*e ≤ t*r) :
    volume.real (germ p (hull V)) - volume.real (germ q (hull T)) ≤
      3*t*volume.real (closedBall (0:Space) 1) := by
  obtain ⟨z,h⟩ := germ_shrink hv ht hs ha hd h₀ h₁ he
  have hf : volume ((fun x => x+z) ⁻¹' germ q (hull T)) ≠ ⊤ := by
    rw [measure_preimage_add_right]
    exact germ_finite q (hull T)
  have hh := measureReal_mono h hf
  have hn : 0 ≤ 1-t := by linarith
  rw [measureReal_def,measureReal_def,measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg _ hn,finrank_euclideanSpace_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hn _)] at hh
  change (1-t)^3*volume.real (germ p (hull V)) ≤ volume.real (germ q (hull T)) at hh
  have hc : 1-3*t ≤ (1-t)^3 := by nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 3-t by linarith)]
  have hb : germ p (hull V) ⊆ closedBall (0:Space) 1 :=
    fun x hx => mem_closedBall.mpr ((dist_zero_right _).trans_le hx.1)
  linarith only [hh,mul_le_mul_of_nonneg_right hc
    (measureReal_nonneg (μ := volume) (s := germ p (hull V))),
    mul_le_mul_of_nonneg_left (measureReal_mono hb (μ := volume) measure_closedBall_lt_top.ne)
      (show 0 ≤ 3*t by positivity)]

end Liu.Fold.Align

/-! ## ShapeAngle — Explicit stability of solid and dihedral angles -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open scoped Pointwise
variable {V T : Finset Space}

open Oler.Power
def unitVol := volume.real (closedBall (0:Space) 1)

structure Movement (V T : Finset Space) (e r : ℝ) : Prop where
  rad : 0 < r
  step : 0 < e
  small : 2*e ≤ r
  forward : ∀ p ∈ V, ∃ q ∈ T, dist p q ≤ e
  reverse : ∀ q ∈ T, ∃ p ∈ V, dist q p ≤ e

namespace Movement
variable (m : Movement V T e r)
include m

theorem cones (hs : 0 < s) (hv : Section V p s r) (ht : Section T q s r)
    (hd : dist p q ≤ e) :
    |volume.real (germ p (hull V)) - volume.real (germ q (hull T))| ≤
      (6*unitVol/r)*e := by
  have hr := m.rad
  have he := m.step
  have h₀ : 0 < 2*e/r := by positivity
  have h₁ := (div_le_one hr).mpr m.small
  have h₂ : 2*e ≤ 2*e/r*r := (div_mul_cancel₀ _ hr.ne').symm.le
  rw [show (6*unitVol/r)*e = 3*(2*e/r)*unitVol by ring]
  exact abs_sub_le_iff.mpr ⟨germ_loss hv ht hs (hull_approx m.forward) hd h₀ h₁ h₂,
    germ_loss ht hv hs (hull_approx m.reverse) (by rwa [dist_comm]) h₀ h₁ h₂⟩

theorem solid (hs : 0 < s) (hv : Section V p s r) (ht : Section T q s r)
    (hd : dist p q ≤ e) :
    |Chamber.solid (hull V) p - Chamber.solid (hull T) q| ≤ 18*unitVol/r*e := by
  rw [Chamber.solid,Chamber.solid,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact (mul_le_mul_of_nonneg_left (m.cones hs hv ht hd) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

theorem dihedral (hs : 0 < s) (hv : Section V (avg {p,a}) s r)
    (ht : Section T (avg {q,b}) s r) (hp : p ≠ a) (hq : q ≠ b)
    (hd : dist p q ≤ e) (hd' : dist a b ≤ e) :
    |Chamber.dihedral (hull V) p a - Chamber.dihedral (hull T) q b| ≤ 9*unitVol/r*e := by
  have hh : dist (avg {p,a}) (avg {q,b}) ≤ e := by
    rw [avg_pair hp,avg_pair hq,dist_smul₀,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    rw [dist_eq_norm,add_sub_add_comm]
    rw [dist_eq_norm] at hd hd'
    linarith [norm_add_le (p-q) (a-b)]
  rw [Chamber.dihedral,Chamber.dihedral,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
  exact (mul_le_mul_of_nonneg_left (m.cones hs hv ht hh) (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq (by ring)

end Movement

end Liu.Fold.Align

/-! ## ShapeTrack — Comparison of kissing-weighted dihedral terms under vertex matching -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open scoped Pointwise
variable {V T : Finset Space}
open Oler.Power
variable {g : Space → Space}

structure Track (V : Finset Space) (g : Space → Space) (e r s : ℝ) : Prop where
  movement : Movement V (V.image g) e r
  inj : Function.Injective g
  close : ∀ p ∈ V, dist p (g p) ≤ e
  length : 0 < s
  vertex : ∀ p ∈ V, Section V p s r ∧ Section (V.image g) (g p) s r
  edge : ∀ p ∈ V, ∀ q ∈ V, p ≠ q →
    (63/50 ≤ ‖p-q‖ ∧ 63/50 ≤ ‖g p-g q‖) ∨
    (Section V (avg {p,q}) s r ∧ Section (V.image g) (avg {g p,g q}) s r)

def sideRate (r : ℝ) := 45*unitVol/r + 120*unitVol

theorem vol_nn : 0 ≤ unitVol := measureReal_nonneg

theorem dih_max (V : Finset Space) (p q : Space) :
    |Chamber.dihedral (hull V) p q| ≤ 3/2*unitVol := by
  have h : germ (avg {p,q}) (hull V) ⊆ closedBall (0:Space) 1 :=
    fun x hx => mem_closedBall.mpr ((dist_zero_right _).trans_le hx.1)
  rw [Chamber.dihedral,abs_of_nonneg (mul_nonneg (by norm_num) measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (measureReal_mono h measure_closedBall_lt_top.ne) (by norm_num)

namespace Track
variable (m : Track V g e r s)
include m

theorem side (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q) :
    |Chamber.dihedral (hull V) p q * value p q -
      Chamber.dihedral (hull (V.image g)) (g p) (g q) * value (g p) (g q)| ≤ sideRate r*e := by
  have hr := m.movement.rad
  have he := m.movement.step
  have hu := vol_nn
  rcases m.edge p hp q hq hn with h|h
  · rw [value,value,kiss,kiss,max_eq_left (by linarith [h.1] : (63/50-‖p-q‖)/(13/50) ≤ 0),
      max_eq_left (by linarith [h.2] : (63/50-‖g p-g q‖)/(13/50) ≤ 0),
      mul_zero,mul_zero,sub_zero,abs_zero]
    unfold sideRate; positivity
  have hd := m.movement.dihedral m.length h.1 h.2 hn (m.inj.ne hn) (m.close p hp) (m.close q hq)
  have hh := Rim.kiss_change he.le (show dist p (g p) ≤ 10*e by linarith [m.close p hp])
    (show dist q (g q) ≤ 10*e by linarith [m.close q hq])
  have hv : |value p q| ≤ 5 := by
    rw [value,abs_of_nonneg (kiss_nonneg _),kiss]
    exact max_le (by norm_num) (by linarith [norm_nonneg (p-q)])
  let d := Chamber.dihedral (hull (V.image g)) (g p) (g q)
  let u := Chamber.dihedral (hull V) p q
  have h₁ := mul_le_mul hd hv (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (dih_max (V.image g) (g p) (g q)) hh (abs_nonneg _) (by positivity)
  change |u * _ - d * _| ≤ _
  rw [show u*value p q-d*value (g p) (g q) =
    (u-d)*value p q + d*(value p q-value (g p) (g q)) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,sideRate]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Track

end Liu.Fold.Align

/-! ## ShapeMass — Termwise Lipschitz bounds for vertex coefficients and chamber correction masses -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open scoped Pointwise
variable {V T : Finset Space}
open Oler.Power
variable {g : Space → Space}

def coefRate (n : ℕ) (r : ℝ) :=
  |(1+12*Oler.b)/(4*π)| * (18*unitVol/r) + |Oler.b/(2*π)| * (n*sideRate r)

namespace Track
variable (m : Track V g e r s)
include m

theorem coef (hp : p ∈ V) :
    |actualCoef V p-actualCoef (V.image g) (g p)| ≤ coefRate V.card r*e := by
  have hr := m.movement.rad
  have he := m.movement.step
  have hu := vol_nn
  have hh := m.movement.solid m.length (m.vertex p hp).1 (m.vertex p hp).2 (m.close p hp)
  have ht : |(∑ q ∈ V.erase p, Chamber.dihedral (hull V) p q * value p q) -
      ∑ q ∈ V.erase p, Chamber.dihedral (hull (V.image g)) (g p) (g q) * value (g p) (g q)| ≤
      V.card * (sideRate r * e) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h₀ : 0 ≤ sideRate r*e := by unfold sideRate; positivity
    have h₁ := sum_le_card_nsmul (V.erase p)
      (fun q => |Chamber.dihedral (hull V) p q * value p q -
        Chamber.dihedral (hull (V.image g)) (g p) (g q) * value (g p) (g q)|)
      (sideRate r*e) fun q hq => m.side hp (mem_of_mem_erase hq) (mem_erase.mp hq).1.symm
    rw [nsmul_eq_mul] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset p V))) h₀)
  rw [actualCoef,actualCoef,← image_erase m.inj,sum_image m.inj.injOn,sub_sub_sub_comm,
    ← mul_sub,← mul_sub]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul,coefRate]
  exact (add_le_add (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ht (abs_nonneg _))).trans_eq (by ring)

theorem mass (hi : closedBall z r ⊆ hull V) (hj : closedBall z r ⊆ hull (V.image g)) :
    |actualMass V - actualMass (V.image g)| ≤
      (|rho| * (3/r * max (volume.real (hull V)) (volume.real (hull (V.image g)))) +
        V.card * coefRate V.card r)*e := by
  have h := m.movement
  have hh := hull_volume hi hj h.rad h.step (show e ≤ r by linarith [h.step,h.small])
    h.forward h.reverse Set.univ
  rw [Set.univ_inter,Set.univ_inter] at hh
  have ht : |(∑ p ∈ V, actualCoef V p) - ∑ p ∈ V, actualCoef (V.image g) (g p)| ≤
      V.card * (coefRate V.card r*e) := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul V
      (fun p => |actualCoef V p-actualCoef (V.image g) (g p)|) _ (fun _ hp => m.coef hp)
  rw [actualMass,actualMass,sum_image m.inj.injOn,sub_sub_sub_comm,← mul_sub]
  apply (abs_sub ..).trans
  rw [abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) ht).trans_eq (by ring)

end Track

end Liu.Fold.Align

/-! ## ShapeEval — Additivity and finite atomic expansions of test integrals -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open scoped Pointwise
variable {V T : Finset Space}
open Oler.Power
variable {g : Space → Space}

variable {φ : Space → ℝ} (h : Bdd φ)
include h

theorem eval_zero : eval 0 φ = 0 := by
  simpa using (eval_sub h 0 0)

theorem eval_add (μ ν : SM) : eval (μ+ν) φ = eval μ φ + eval ν φ := by
  have hh := eval_sub h (μ+ν) ν
  rw [add_sub_cancel_right] at hh
  linarith

theorem eval_sum (V : Finset Space) (μ : Space → SM) :
    eval (∑ p ∈ V, μ p) φ = ∑ p ∈ V, eval (μ p) φ := by
  induction V using Finset.induction_on with
  | empty => simp only [sum_empty,eval_zero h]
  | @insert p V hp ih => rw [sum_insert hp,sum_insert hp,eval_add h,ih]

theorem eval_atom_pos (p : Space) (hc : 0 ≤ C) :
    eval (C • atom p) φ = C*φ p := by
  let _ : IsFiniteMeasure (ENNReal.ofReal C • Measure.dirac p) :=
    by
      constructor
      rw [_root_.smul_apply,smul_eq_mul]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
  rw [eval_eq h (ENNReal.ofReal C • Measure.dirac p) 0 (by
    intro F hf
    rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hc,smul_apply,smul_eq_mul,
      atom,Measure.toSignedMeasure_apply_measurable hf]
    simp),integral_smul_measure,integral_dirac,integral_zero_measure,sub_zero,smul_eq_mul]
  rw [ENNReal.toReal_ofReal hc]

theorem eval_atom (p : Space) (C : ℝ) :
    eval (C • atom p) φ = C*φ p := by
  rcases le_total 0 C with hc|hc
  · exact eval_atom_pos h p hc
  have hh := eval_sub h (0:SM) (C • atom p)
  rw [zero_sub,show -(C • atom p) = (-C) • atom p by exact (_root_.neg_smul C (atom p)).symm,eval_atom_pos h p (by linarith),eval_zero h] at hh
  linarith

end Liu.Fold.Align

/-! ## ShapeTest — Splitting a bounded Lipschitz test into vertex, volume and barycenter terms -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open scoped Pointwise
variable {V T : Finset Space}
open Oler.Power
variable {g : Space → Space}

def contents (V : Finset Space) : SM := rho • boundedPart volume (hull V) (hull_finite V)

theorem geo_eval {φ : Space → ℝ} (h : Bdd φ) (V : Finset Space) :
    eval (geometric V) φ = (∑ p ∈ V, actualCoef V p * φ p) -
      eval (contents V) φ + actualMass V * φ (avg V) := by
  rw [geometric,eval_add h,eval_sub h,eval_atom h,eval_sum h]
  simp only [eval_atom h,contents]

theorem move_atom {φ w : Space → ℝ} (h : Probe o w φ)
    (hh : |A-B| ≤ C*e) (hd : dist p q ≤ e) :
    |A*φ p - B*φ q| ≤ (2*|A| + C)*e := by
  rw [show A*φ p-B*φ q = A*(φ p-φ q) + (A-B)*φ q by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul_of_nonneg_left ((h.short p q).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))) (abs_nonneg A)
  have h₂ := mul_le_of_le_one_right (abs_nonneg (A-B)) (show |φ q| ≤ 1 from h.test.small q)
  linarith only [h₁,h₂,hh]

def volRate (V T : Finset Space) (r : ℝ) :=
  |rho| * (3/r * max (volume.real (hull V)) (volume.real (hull T)))

namespace Track
variable (m : Track V g e r s)
include m

theorem centroid (hv : V.Nonempty) : dist (avg V) (avg (V.image g)) ≤ e := by
  have hn : (0:ℝ) < V.card := by exact_mod_cast card_pos.mpr hv
  rw [avg,avg,card_image_of_injective _ m.inj,sum_image m.inj.injOn,dist_eq_norm,
    ← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (inv_mul_le_iff₀ hn).mpr
  apply (norm_sum_le ..).trans
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul V (fun p => ‖p-g p‖) e
    (fun p hp => by rw [← dist_eq_norm];exact m.close p hp)

theorem contents_change (hi : closedBall z r ⊆ hull V) (hj : closedBall z r ⊆ hull (V.image g))
    {φ : Space → ℝ} (hφ : Bdd φ) :
    |eval (contents V) φ - eval (contents (V.image g)) φ| ≤ 2*volRate V (V.image g) r * e := by
  rw [← eval_sub hφ,mul_assoc]
  apply (eval_bound hφ _).trans
  apply var_bound
  intro F hf
  rw [sub_apply,contents,contents,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    part_apply hf,part_apply hf,← mul_sub,abs_mul]
  have h := m.movement
  have hh := hull_volume hi hj h.rad h.step (by linarith [h.step,h.small])
    h.forward h.reverse F
  unfold volRate
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)
end Track

end Liu.Fold.Align

/-! ## ShapeResponse — Quantitative variation of one geometric chamber for a fixed test -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open scoped Pointwise
variable {V T : Finset Space}
open Oler.Power
variable {g : Space → Space}

def responseRate (V T : Finset Space) (r : ℝ) :=
  (∑ p ∈ V, (2*|actualCoef V p| + coefRate V.card r)) +
    2*volRate V T r + (2*|actualMass V| + (volRate V T r + V.card * coefRate V.card r))

namespace Track
variable (m : Track V g e r s)
include m

theorem response (hv : V.Nonempty) (hi : closedBall z r ⊆ hull V)
    (hj : closedBall z r ⊆ hull (V.image g)) {w φ : Space → ℝ} (h : Probe o w φ) :
    |eval (geometric V) φ - eval (geometric (V.image g)) φ| ≤ responseRate V (V.image g) r * e := by
  have h₁ : |(∑ p ∈ V, actualCoef V p * φ p) -
      (∑ p ∈ V, actualCoef (V.image g) (g p) * φ (g p))| ≤
      (∑ p ∈ V, (2*|actualCoef V p| + coefRate V.card r)) * e := by
    rw [← sum_sub_distrib,sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp =>
      move_atom h (m.coef hp) (m.close _ hp))
  have h₂ := m.contents_change hi hj h.test
  have h₃ := move_atom h (m.mass hi hj) (m.centroid hv)
  rw [geo_eval h.test,geo_eval h.test,sum_image m.inj.injOn,add_sub_add_comm,
    sub_sub_sub_comm,responseRate,add_mul,add_mul]
  exact (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add h₁ h₂)) h₃)

theorem tagged (hv : V.Nonempty) (hi : closedBall z r ⊆ hull V)
    (hj : closedBall z r ⊆ hull (V.image g)) {w φ : Space → ℝ} (h : Probe o w φ) :
    |w (avg V)*eval (geometric V) φ -
      w (avg (V.image g))*eval (geometric (V.image g)) φ| ≤
        (2*variation (geometric V) + responseRate V (V.image g) r) * e := by
  have h₁ := mul_le_mul ((h.lip (avg V) (avg (V.image g))).trans
      (mul_le_mul_of_nonneg_left (m.centroid hv) (by norm_num : (0:ℝ) ≤ 2)))
    (eval_bound h.test (geometric V)) (abs_nonneg _) (by linarith [m.movement.step])
  have h₂ := mul_le_of_le_one_left
    (abs_nonneg (eval (geometric V) φ - eval (geometric (V.image g)) φ))
    ((abs_of_nonneg (h.value (avg (V.image g))).1).trans_le (h.value _).2)
  let a := w (avg V)
  let b := w (avg (V.image g))
  let u := eval (geometric V) φ
  let v := eval (geometric (V.image g)) φ
  rw [show a*u-b*v = (a-b)*u + b*(u-v) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add h₁ (h₂.trans (m.response hv hi hj h))).trans_eq (by ring)

end Track

end Liu.Fold.Align
