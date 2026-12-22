module

public import Packing.FoldLow
public import Oler.DiskCap
public import Oler.Shallow

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## RimCos — Weighted bisectors at shallow sites and angles between neighboring projections -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}


theorem d_min (h : 0 ≤ v ∧ v ≤ 1/2) : 0.866 ≤ d v := by
  obtain ⟨h₁,h₂,h₃⟩ := d_bounds h.1 h.2
  nlinarith [h.1,h.2]

theorem d_linear (h : 0 ≤ v ∧ v ≤ 1/2) : 1 - 0.268*v ≤ d v := by
  obtain ⟨_,_,h₃⟩ := d_bounds h.1 h.2
  nlinarith [h.1,h.2,d_min h,mul_nonneg h.1 (show 0 ≤ 1/2 - v by linarith [h.2])]

theorem cross_bound (hv : 0 ≤ v ∧ v ≤ 1/2) (hw : 0 ≤ w ∧ w ≤ 1/2) :
    1-2*v*w ≤ 1.156*d v*d w := by
  have h := mul_le_mul (d_linear hv) (d_linear hw)
    (by linarith [hw.2]) (by linarith [d_min hv])
  nlinarith only [h,mul_nonneg hv.1 hw.1,mul_nonneg (sub_nonneg.mpr hv.2)
    (sub_nonneg.mpr hw.2)]

theorem length_bound {a : ℝ} (hv : 0 ≤ v ∧ v ≤ 1/2)
    (hx : 0.866 ≤ x) (hy : 0.866 ≤ y ∧ y ≤ 1.16)
    (ha : 0 ≤ a) (h : x^2 + weight v ≤ (1+2*a)*x) :
    x^2 - (d v)^2 ≤ 1.156*y*(x-d v)+2*x*a := by
  rcases le_total x (d v) with hh|hh
  · have ht := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ x+d v-1.156*y by linarith only [d_min hv,hy.2,hx])
    nlinarith only [ht,mul_nonneg (show 0 ≤ x by linarith) ha]
  unfold weight at h
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1.156*y-1 by linarith [hy.1])]

theorem cos_bound {a b c : ℝ} (hv : 0 ≤ v ∧ v ≤ 1/2) (hw : 0 ≤ w ∧ w ≤ 1/2)
    (hx : 0.866 ≤ x ∧ x ≤ 1.16) (hy : 0.866 ≤ y ∧ y ≤ 1.16)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x^2 + weight v ≤ (1+2*a)*x) (h' : y^2 + weight w ≤ (1+2*b)*y)
    (hd : 1 ≤ (v-w)^2 + x^2 + y^2 - 2*x*y*c) :
    c ≤ 0.578 + 1.16*(a+b) := by
  have hx' : 0 < x := by linarith [hx.1]
  have hy' : 0 < y := by linarith [hy.1]
  have h₁ := length_bound hv hx.1 hy ha h
  have h₂ := length_bound hw hy.1 ⟨d_min hv,by linarith [(d_bounds hv.1 hv.2).2.1]⟩ hb h'
  apply le_of_mul_le_mul_left _ (show 0 < 2*x*y by positivity)
  linarith only [h₁,h₂,cross_bound hv hw,hd,(d_bounds hv.1 hv.2).2.2,
    (d_bounds hw.1 hw.2).2.2,mul_nonneg (mul_nonneg hx'.le ha)
    (show 0 ≤ 1.16*y-1 by linarith [hy.1]),mul_nonneg (mul_nonneg hy'.le hb)
    (show 0 ≤ 1.16*x-1 by linarith [hx.1])]

end Liu.Fold.Rim

/-! ## RimArc — Linear angle loss from a bound on the central angle cosine -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}


theorem secant {g E : ℝ} (hg : 0 ≤ g) (he : 0 ≤ E) (hm : E ≤ 0.156)
    (hc : cos g ≤ 0.578 + 1.16*E) : 0.95-2*E ≤ g := by
  have h₀ : 0.578 ≤ cos 0.95 := by
    have h := Real.sum_lt_cos (x := 0.95) (by norm_num) (n := 4) (by decide) (by decide)
    norm_num [sum_range_succ] at h ⊢
    linarith
  have h₁ : 0.578 + 1.16*0.156 ≤ cos (0.95 - 2*0.156) := by
    have h := Real.sum_lt_cos (x := 0.95-2*0.156) (by norm_num) (n := 4) (by decide) (by decide)
    norm_num [sum_range_succ] at h ⊢
    linarith
  let a := (250/39)*E
  have ha : 0 ≤ a := by unfold a;positivity
  have hb : 0 ≤ 1-a := by unfold a;linarith
  have hx : (0.95:ℝ) ∈ Set.Icc (-(π/2)) (π/2) := by constructor <;> linarith [pi_gt_three]
  have hy : (0.95-2*0.156:ℝ) ∈ Set.Icc (-(π/2)) (π/2) :=
    by constructor <;> linarith [pi_gt_three]
  have hs := strictConcaveOn_cos_Icc.concaveOn.2 hx hy hb ha (by ring)
  simp only [smul_eq_mul] at hs
  rw [show (1-a)*0.95+a*(0.95-2*0.156) = 0.95-2*E by unfold a;ring] at hs
  by_contra! hn
  have hh := cos_lt_cos_of_nonneg_of_le_pi hg (show 0.95-2*E ≤ π by linarith [pi_gt_three]) hn
  have ht := (add_le_add (mul_le_mul_of_nonneg_left h₀ hb)
    (mul_le_mul_of_nonneg_left h₁ ha)).trans hs
  unfold a at ht
  linarith only [ht,hc,hh]

def len (p q : Point) := ‖q.2 - p.2‖

theorem len_eq (p q : Point) : len p q = ‖Angles.vec p q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,Complex.sq_norm,Complex.normSq_apply]
  simp [Angles.vec,Fin.sum_univ_two,Real.norm_eq_abs,sq]

theorem separation (p : Point) (h : 1 ≤ d2 q r) :
    1 ≤ (q.1-r.1)^2 + (len p q)^2 + (len p r)^2 -
      2*len p q*len p r*cos (Angles.az p q - Angles.az p r) := by
  have ht (v : Point) : len p v * cos (Angles.az p v) = v.2 0-p.2 0 ∧
      len p v * sin (Angles.az p v) = v.2 1-p.2 1 := by
    rw [len_eq,Angles.az,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
    exact ⟨rfl,rfl⟩
  rw [Angles.coord] at h
  have he (v : Point) : (len p v)^2 = (v.2 0-p.2 0)^2 + (v.2 1-p.2 1)^2 := by
    rw [len,EuclideanSpace.norm_sq_eq];simp [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  rw [cos_sub,he,he,show 2*len p q*len p r*
      (cos (Angles.az p q)*cos (Angles.az p r)+sin (Angles.az p q)*sin (Angles.az p r)) =
      2*((len p q*cos (Angles.az p q))*(len p r*cos (Angles.az p r))+
      (len p q*sin (Angles.az p q))*(len p r*sin (Angles.az p r))) by ring,
    (ht q).1,(ht q).2,(ht r).1,(ht r).2]
  linarith only [h]

end Liu.Fold.Rim

/-! ## RimCut — Locating cuts that meet a disk of radius equal to the weighted inradius divided by √3 -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}


def rad (p : Point) := radius p.1 / √3
def cut (p q : Point) := ((len p q)^2 + weight q.1 - weight p.1)/(2*len p q)
def slack (p q : Point) := cut p q / radius p.1 - 1/2
def active (P : Finset Point) (p : Point) :=
  (P.erase p).filter fun q => cut p q ≤ rad p

theorem rt : 1.732 ≤ √3 ∧ √3 ≤ 1.733 := by
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]

theorem radius_bounds (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2) : 0.732 ≤ radius p.1 ∧ radius p.1 ≤ 1 := by
  change 0.732 ≤ 2*d p.1-1 ∧ 2*d p.1-1 ≤ 1
  constructor <;> linarith [d_min hp,(d_bounds hp.1 hp.2).2.1]

theorem len_lower (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2)
    (hq : 0 ≤ q.1 ∧ q.1 ≤ 1/2) (hd : 1 ≤ d2 p q) : 0.866 ≤ len p q := by
  rw [d2,norm_sub_rev] at hd
  unfold len
  nlinarith only [hd,mul_nonneg (show 0 ≤ 1/2+(p.1-q.1) by linarith [hp.1,hq.2])
    (show 0 ≤ 1/2-(p.1-q.1) by linarith [hp.2,hq.1]),norm_nonneg (q.2-p.2)]

theorem cut_lower (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2)
    (hq : 0 ≤ q.1 ∧ q.1 ≤ 1/2) (hd : 1 ≤ d2 p q) : radius p.1 / 2 ≤ cut p q := by
  rw [cut,le_div_iff₀ (by linarith [len_lower hp hq hd] : 0 < 2*len p q)]
  have ht := bisector hp.1 hp.2 hq.1 hq.2 (norm_nonneg (q.2-p.2)) (by rw [norm_sub_rev];exact hd)
  unfold len
  linarith only [ht]

theorem near_data (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2) (hq : 0 ≤ q.1 ∧ q.1 ≤ 1/2)
    (hd : 1 ≤ d2 p q) (hc : cut p q ≤ rad p) :
    (0 ≤ slack p q ∧ slack p q ≤ 0.078) ∧ (0.866 ≤ len p q ∧ len p q ≤ 1.16) ∧
    (len p q)^2 + weight q.1 ≤ (1+2*slack p q)*len p q := by
  have hl := len_lower hp hq hd
  have hu := radius_bounds hp
  have hr : 0 < radius p.1 := by linarith
  have he : cut p q = (1/2 + slack p q)*radius p.1 := by
    rw [slack,add_sub_cancel,div_mul_cancel₀ _ hr.ne']
  have ha : 0 ≤ slack p q := by
    rw [slack,sub_nonneg,le_div_iff₀ hr]
    linarith [cut_lower hp hq hd]
  have hb : slack p q ≤ 0.078 := by
    rw [rad,div_eq_mul_one_div] at hc
    have h : 1 / √3 ≤ 0.578 := by rw [div_le_iff₀ (by positivity)]; linarith [rt.1]
    apply le_of_mul_le_mul_right _ hr
    linarith only [he,hc,mul_le_mul_of_nonneg_left h hr.le]
  have hx : (len p q)^2 + weight q.1 ≤ (1+2*slack p q)*len p q := by
    have ha' : weight p.1 ≤ (1-radius p.1)*len p q := by
      change d p.1 * (1-d p.1) ≤ (1-(2*d p.1-1))*len p q
      have ht := (d_bounds hp.1 hp.2).2.1
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 2*len p q-d p.1 by linarith)]
    have hm := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hu.2)) (show 0 ≤ len p q by linarith)
    rw [cut,div_eq_iff (by linarith : 2*len p q ≠ 0)] at he
    linarith only [he,ha',hm]
  refine ⟨⟨ha,hb⟩,⟨hl,?_⟩,hx⟩
  have hq₀ := d_bounds hq.1 hq.2
  have hw : 0 ≤ weight q.1 := mul_nonneg (by linarith) (by linarith)
  apply le_of_mul_le_mul_right _ (show 0 < len p q by linarith)
  linarith only [hx,hw,mul_le_mul_of_nonneg_right
    (show 1+2*slack p q ≤ 1.16 by linarith) (show 0 ≤ len p q by linarith)]

end Liu.Fold.Rim

/-! ## RimSix — Bounding the sum of segment weights for any number of neighbors -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}


def ratio (p q : Point) := 1 - 12.8*slack p q

theorem six (hy : Packing P) (hs : Slab P) (hp : p ∈ P) :
    ∑ q ∈ active P p, ratio p q ≤ 6 := by
  have h (q) (hq : q ∈ active P p) : q ∈ P ∧ 1 ≤ d2 p q ∧ cut p q ≤ rad p := by
    obtain ⟨hq,hc⟩ := mem_filter.mp hq
    obtain ⟨hn,hq⟩ := mem_erase.mp hq
    exact ⟨hq,hy hp hq hn.symm,hc⟩
  have hh (q) (hq : q ∈ active P p) :=
    near_data (hs _ hp) (hs _ (h q hq).1) (h q hq).2.1 (h q hq).2.2
  by_cases hc : (active P p).card ≤ 6
  · refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun q hq => ?_) ?_
    · unfold ratio;linarith only [(hh q hq).1.1]
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc
  have hn : 7 ≤ (active P p).card := by omega
  have hb (q) : -π ≤ Angles.az p q ∧ Angles.az p q ≤ π :=
    ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  have ht := Angles.cyclic (active P p) (Angles.az p) (slack p) 0.95 2 (by omega) hb
    (fun q hq r hr hn g hg he => by
      obtain ⟨ha,hx,h₁⟩ := hh q hq
      obtain ⟨hb,hy',h₂⟩ := hh r hr
      apply secant hg (add_nonneg ha.1 hb.1) (by linarith only [ha.2,hb.2])
      rw [he]
      exact cos_bound (hs _ (h q hq).1) (hs _ (h r hr).1) hx hy' ha.1 hb.1 h₁ h₂
        (separation p (hy (h q hq).1 (h r hr).1 hn)))
  rw [show (∑ q ∈ active P p, ratio p q) =
    ((active P p).card:ℝ) - 12.8 * ∑ q ∈ active P p, slack p q by
      simp only [ratio,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]]
  linarith only [ht,show (7:ℝ) ≤ (active P p).card by exact_mod_cast hn,pi_lt_d2]

end Liu.Fold.Rim

/-! ## RimSegment — Secant bound on circular segment area as a function of tangent offset -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}


open Oler.Diagram

def size (p : Point) := (rad p)^2 * (π/6-√3/4)

theorem size_nn (p : Point) : 0 ≤ size p :=
  mul_nonneg (sq_nonneg _) (by linarith [pi_gt_three,rt.2])

theorem segment_chord {R a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    (R-a)*(∫ t in b..R, 2*√(R^2-t^2)) ≤ (R-b)*(∫ t in a..R, 2*√(R^2-t^2)) := by
  let f := fun t : ℝ => 2*√(R^2-t^2)
  have hf : Continuous f := by unfold f;fun_prop
  have h (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) : f t ≤ f s := by
    unfold f
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (sub_le_sub_left (pow_le_pow_left₀ hs ht 2) _)) (by norm_num)
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_const (y := f b)).intervalIntegrable ..) (hf.intervalIntegrable ..)
    (fun t ht => h t b (ha.trans ht.1) ht.2)
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) hb
    (hf.intervalIntegrable ..) ((continuous_const (y := f b)).intervalIntegrable ..)
    (fun t ht => h b t (ha.trans hab) ht.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁ h₂
  change (R-a)*(∫ t in b..R, f t) ≤ (R-b)*(∫ t in a..R, f t)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b R)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hab)]

theorem cap_integral {R a : ℝ} (hr : 0 < R) (ha : 0 ≤ a) (hh : a ≤ R) :
    volume.real (Oler.Diagram.cap R a) ≤ ∫ t in a..R, 2*√(R^2-t^2) := by
  have h : R*cos (arccos (a/R)) = a := by
    rw [cos_arccos (by linarith [div_nonneg ha hr.le]) ((div_le_one hr).mpr hh),
      mul_div_cancel₀ _ hr.ne']
  have he := segment_integral hr (arccos_nonneg (a/R)) (arccos_le_pi _)
  have hc := cap_cost hr (arccos_nonneg (a/R)) (arccos_le_pi _)
  rw [h] at he hc
  exact hc.trans_eq he.symm

theorem circle_data (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2) :
    0 < rad p ∧ rad p ≤ 1 ∧ radius p.1 / 2 < rad p ∧
      rad p - radius p.1 / 2 ≤ 0.078 * radius p.1 := by
  have h := radius_bounds hp
  have h₁ : 0 < radius p.1 := by linarith
  have h₂ : 0.5 < 1 / √3 := by rw [lt_div_iff₀ (by positivity)];linarith [rt.2]
  have h₃ : 1 / √3 ≤ 0.578 := by rw [div_le_iff₀ (by positivity)];linarith [rt.1]
  rw [rad,div_eq_mul_one_div]
  have hn := mul_lt_mul_of_pos_left h₂ h₁
  have hm := mul_le_mul_of_nonneg_left h₃ h₁.le
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end Liu.Fold.Rim

/-! ## RimCap — Refining the planar segment estimate to weighted cutting distances -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}


open Oler.Diagram Oler.Isodiametric

theorem cap_bound (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2) (hq : 0 ≤ q.1 ∧ q.1 ≤ 1/2)
    (hd : 1 ≤ d2 p q) (hc : cut p q ≤ rad p) :
    volume.real (Oler.Diagram.cap (rad p) (cut p q)) ≤ ratio p q * size p := by
  obtain ⟨hr,_,hs,ht⟩ := circle_data hp
  have ha := cut_lower hp hq hd
  have h₀ : 0 < radius p.1 := by linarith [(radius_bounds hp).1]
  have he := segment_integral hr (by positivity : 0 ≤ π/6) (by linarith [pi_pos])
  rw [cos_pi_div_six,sin_pi_div_six,
    show rad p * (√3/2) = radius p.1/2 by unfold rad;field_simp,
    show (1:ℝ)/2*(√3/2) = √3/4 by ring] at he
  have hh := segment_chord (by linarith : 0 ≤ radius p.1/2) ha hc
  rw [he] at hh
  refine (cap_integral hr (by linarith) hc).trans ?_
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
  refine hh.trans ?_
  conv_rhs => rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (size_nn p)
  have hn := (near_data hp hq hd hc).1.1
  have hl : cut p q = (1/2 + slack p q)*radius p.1 := by
    rw [slack,add_sub_cancel,div_mul_cancel₀ _ h₀.ne']
  rw [ratio]
  linarith only [hl,mul_le_mul_of_nonneg_left ht hn,mul_nonneg hn h₀.le]

def missing (p q : Point) :=
  closedBall p.2 (rad p) ∩ {x | power q x ≤ power p x}

theorem rotate_bound (hl : 0 < len p q) :
    volume.real (missing p q) ≤ volume.real (Oler.Diagram.cap (rad p) (cut p q)) := by
  let w := xy (len p q,0)
  have hw : ‖w‖ = len p q := by
    simp [w,xy,EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sqrt_sq_eq_abs,abs_of_pos hl]
  let T := (ℝ ∙ ((q.2-p.2)-w))ᗮ.reflection
  have he : T (q.2-p.2) = w := Submodule.reflection_sub hw.symm
  let f := fun x => T (x-p.2)
  have hf : MeasurePreserving f volume volume :=
    T.measurePreserving.comp (measurePreserving_sub_right volume p.2)
  have hi (x : Plane) : ⟪x-p.2,q.2-p.2⟫ = len p q * f x 0 := by
    rw [← T.inner_map_map,he]
    simp [w,xy,f,PiLp.inner_apply,Fin.sum_univ_two]
  have ht : missing p q ⊆ f ⁻¹' Oler.Diagram.cap (rad p) (cut p q) := by
    rintro x ⟨hx,h⟩
    refine ⟨?_,?_⟩
    · rw [mem_closedBall,dist_zero_right,show f x = T (x-p.2) from rfl,T.norm_map,← dist_eq_norm]
      exact hx
    have hg := sub_nonpos.mpr (show power q x ≤ power p x from h)
    rw [power_gap,hi] at hg
    change cut p q ≤ f x 0
    rw [cut,div_le_iff₀ (by positivity)]
    change (len p q)^2 + weight q.1 - weight p.1 - 2*(len p q*f x 0) ≤ 0 at hg
    linarith only [hg]
  have hm := (cap_compact (rad p) (cut p q)).measurableSet.nullMeasurableSet (μ := volume)
  exact (measureReal_mono ht (by rw [hf.measure_preimage hm]; exact (cap_compact _ _).measure_lt_top.ne)).trans_eq
    (hf.measureReal_preimage hm)

end Liu.Fold.Rim

/-! ## RimPlanar — Hexagonal area bound for a single weighted region without a global planar graph or bounded power cell -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}


def zone (P : Finset Point) (p : Point) := closedBall p.2 1 ∩ powerCell P p

theorem disk_cover (hy : Packing P) (hs : Slab P) (hp : p ∈ P) :
    closedBall p.2 (rad p) ⊆ zone P p ∪ ⋃ q ∈ active P p, missing p q := by
  intro a ha
  by_cases h : a ∈ powerCell P p
  · exact Or.inl ⟨closedBall_subset_closedBall (circle_data (hs _ hp)).2.1 ha,h⟩
  right
  change ¬ ∀ q ∈ P, power p a ≤ power q a at h
  push Not at h
  obtain ⟨q,hq,hx⟩ := h
  have hn : q ≠ p := by intro he; rw [he] at hx; exact lt_irrefl _ hx
  have hl := Oler.Diagram.sep_proj (hs _ hp) (hs _ hq) (hy hp hq hn.symm)
  refine Set.mem_iUnion₂.mpr ⟨q,mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hq⟩,?_⟩,ha,hx.le⟩
  have hh := sub_nonpos.mpr hx.le
  rw [Oler.Diagram.power_gap] at hh
  rw [mem_closedBall,dist_eq_norm] at ha
  rw [cut,len,div_le_iff₀ (by positivity)]
  linarith only [hh,(real_inner_le_norm (a-p.2) (q.2-p.2)).trans
    (mul_le_mul_of_nonneg_right ha hl.le)]

theorem planar (hy : Packing P) (hs : Slab P) (hp : p ∈ P) :
    √3/2*(radius p.1)^2 ≤ volume.real (zone P p) := by
  have hh := circle_data (hs _ hp)
  have he := Slicing.closed_disk p.2 ((rad p)^2)
  rw [sqrt_sq hh.1.le,max_eq_left (sq_nonneg _)] at he
  have hsub : zone P p ∪ (⋃ q ∈ active P p, missing p q) ⊆ closedBall p.2 1 :=
    Set.union_subset Set.inter_subset_left (Set.iUnion₂_subset fun _ _ =>
      Set.inter_subset_left.trans (closedBall_subset_closedBall hh.2.1))
  have ht : π*(rad p)^2 ≤ volume.real (zone P p) + 6*size p := by
    rw [← he]
    refine (measureReal_mono (disk_cover hy hs hp)
      (measure_ne_top_of_subset hsub measure_closedBall_lt_top.ne)).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl
      ((measureReal_biUnion_finset_le (active P p) (missing p)).trans ?_))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (six hy hs hp) (size_nn p))
    rw [sum_mul]
    apply sum_le_sum
    intro q hq
    obtain ⟨hq,hc⟩ := mem_filter.mp hq
    obtain ⟨hn,hq⟩ := mem_erase.mp hq
    have hd := hy hp hq hn.symm
    exact (rotate_bound (Oler.Diagram.sep_proj (hs _ hp) (hs _ hq) hd)).trans
      (cap_bound (hs _ hp) (hs _ hq) hd hc)
  have hr : (rad p)^2 = (radius p.1)^2/3 := by
    rw [rad,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [size,hr] at ht
  linarith only [ht]

end Liu.Fold.Rim
