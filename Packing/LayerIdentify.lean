module

public import Packing.AnnularTest

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## LayerAngle — One-sided shell azimuth bound with slope four and a strict margin -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

namespace Stratum
variable {l k u v d h z z' c m g α β : ℝ}

theorem sine_bound (h : π/3 ≤ u) (h' : u ≤ 2*π/3) : 3/4 ≤ sin u := by
  have hs : (3:ℝ)/4 ≤ sin (π/3) := by
    rw [sin_pi_div_three]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg (3:ℝ)]
  rcases le_or_gt u (π/2) with he|he
  · exact hs.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) he h)
  rw [← Real.sin_pi_sub u]
  exact hs.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith) (by linarith))

theorem cos_floor (hu : 0 ≤ u) (ha : π/3 ≤ 2*π/3-4*u) :
    -(1/2) + 3*u ≤ cos (2*π/3-4*u) := by
  have he : cos (2*π/3) = -(1/2) := by
    rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three]
  rcases hu.eq_or_lt with hu|hu
  · rw [← hu];simp [he]
  obtain ⟨t,⟨ht,ht'⟩,h⟩ := exists_hasDerivAt_eq_slope cos (fun t => -sin t)
    (by linarith : 2*π/3-4*u < 2*π/3) continuous_cos.continuousOn (fun x _ => hasDerivAt_cos x)
  have hs := sine_bound (ha.trans ht.le) ht'.le
  rw [eq_div_iff (by linarith : 2*π/3-(2*π/3-4*u) ≠ 0),he] at h
  linarith [mul_le_mul_of_nonneg_right hs hu.le]

theorem azimuth_gap (hg : 0 ≤ g) (hu : 0 ≤ u) (h₁ : cos g < 1/2)
    (h₂ : cos g ≤ -(1/2)+3*u) : 2*π/3-4*u ≤ g := by
  by_contra! h
  have hl := cos_lt_cos_of_nonneg_of_le_pi hg
    (by linarith [pi_pos] : 2*π/3-4*u ≤ π) h
  rcases le_total (π/3) (2*π/3-4*u) with ha|ha
  · exact hl.not_ge (h₂.trans (cos_floor hu ha))
  have ht := cos_lt_cos_of_nonneg_of_le_pi hg
    (by linarith [pi_pos] : π/3 ≤ π) (h.trans_le ha)
  rw [cos_pi_div_three] at ht
  exact ht.not_ge h₁.le

end Stratum

end Liu.Fold.Align

/-! ## LayerHeight — Transverse radius and height under triangular layer constraints -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

namespace Stratum
variable {l k u v d z z' c m g α β : ℝ}

def H := √((2:ℝ)/3)
def base (l : ℝ) := l^2 / √3
def rise (l : ℝ) := √(l^2 - (base l)^2)

structure Range (l : ℝ) : Prop where
  lo : 1 ≤ l
  hi : l ≤ 1.26

theorem H_sq : H^2 = 2/3 := sq_sqrt (by norm_num)
theorem H_pos : 0 < H := by unfold H;positivity
theorem base_sq (l : ℝ) : (base l)^2 = l^4/3 := by
  rw [base,div_pow,Real.sq_sqrt (by norm_num)]
  ring

namespace Range
variable (h : Range l)
include h

theorem pos : 0 < l := by linarith [h.lo]

theorem sq : 1 ≤ l^2 ∧ l^2 ≤ 1.5876 := by
  constructor <;> nlinarith [h.lo,h.hi]

theorem base_pos : 0 < base l := by
  have := h.pos
  unfold base;positivity

theorem height_sq : (rise l)^2 = l^2 - l^4/3 := by
  rw [rise,base_sq,sq_sqrt]
  nlinarith [h.sq.1,h.sq.2]

theorem low : H ≤ rise l := by
  apply le_of_sq_le_sq _ (show 0 ≤ rise l from Real.sqrt_nonneg _)
  rw [H_sq,h.height_sq]
  nlinarith [mul_nonneg (sub_nonneg.mpr h.sq.1) (by linarith [h.sq.2] : 0 ≤ 2-l^2)]

theorem high : rise l ≤ H + (l-1) := by
  have hp := add_nonneg H_pos.le (sub_nonneg.mpr h.lo)
  apply le_of_sq_le_sq _ hp
  rw [h.height_sq,add_sq,H_sq]
  have he := mul_nonneg (sub_nonneg.mpr h.sq.1) (sub_nonneg.mpr h.sq.1)
  have hh : 1/2 ≤ H := by nlinarith [H_pos,H_sq]
  have h₁ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h.lo)
  have h₂ := mul_nonneg (sub_nonneg.mpr h.lo) (by linarith [h.hi] : 0 ≤ 2-l)
  nlinarith only [he,h₁,h₂,sq_nonneg (l-1)]

theorem ceiling : rise l ≤ l := by
  apply le_of_sq_le_sq _ h.pos.le
  rw [h.height_sq]
  linarith [show 0 ≤ l^4 by positivity]

theorem diff (hk : Range k) : (rise l-rise k)^2 ≤ (l+k-2)^2 := by
  rw [sq_le_sq,abs_of_nonneg (by linarith [h.lo,hk.lo] : 0 ≤ l+k-2),abs_le]
  constructor <;> linarith [h.low,h.high,hk.low,hk.high,h.lo,hk.lo]

theorem axial (hk : Range k) : (l^2+k^2-1)/2 < l * rise k := by
  have hn : 0 < rise k := H_pos.trans_le hk.low
  have hm : rise k ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [hk.height_sq]
    nlinarith [sq_nonneg (k^2-1.5)]
  have h₀ : 1.26^2+k^2-1 < 2*1.26*rise k := by
    rw [← sq_lt_sq₀ (by nlinarith [hk.sq.1] : 0 ≤ 1.26^2+k^2-1) (by positivity)]
    rw [mul_pow,hk.height_sq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk.sq.1) (sub_nonneg.mpr hk.sq.2),hk.sq.2]
  nlinarith only [h₀,mul_nonneg (sub_nonneg.mpr h.hi)
    (by linarith [h.lo,hm] : 0 ≤ 1.26+l-2*rise k)]

end Range

end Stratum

end Liu.Fold.Align

/-! ## LayerChord — Moving both points to the boundary by arc chords and a strict axial inequality -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

namespace Stratum
variable {l k u v d z z' c m g α β : ℝ}

structure Cone (l z r : ℝ) : Prop where
  lengths : Range l
  up : 0 ≤ z
  horiz : 0 ≤ r
  sq : z^2 + r^2 = l^2
  small : r ≤ base l

namespace Cone
variable (h : Cone l z r)
include h

theorem floor : rise l ≤ z := by
  apply le_of_sq_le_sq _ h.up
  rw [h.lengths.height_sq,← base_sq,← h.sq]
  linarith [pow_le_pow_left₀ h.horiz h.small 2]

theorem chord : l*(base l-r) + rise l*r ≤ z*base l := by
  apply le_of_sq_le_sq _ (mul_nonneg h.up h.lengths.base_pos.le)
  have he : (z*base l)^2 - (l*(base l-r) + rise l*r)^2 =
      2*l*(l-rise l)*r*(base l-r) := by
    have ht : (rise l)^2 = l^2 - (base l)^2 := by rw [base_sq,h.lengths.height_sq]
    linear_combination (norm := ring) (base l)^2 * h.sq - r^2 * ht
  have hn := sub_nonneg.mpr h.lengths.ceiling
  have hn' := sub_nonneg.mpr h.small
  have := h.lengths.pos
  have := h.horiz
  exact sub_nonneg.mp (he.symm ▸ (show 0 ≤ 2*l*(l-rise l)*r*(base l-r) by positivity))

theorem move (ha : 0 ≤ A) (hd : d < A*l) (hh : A*z+B*r ≤ d) :
    A*rise l+B*base l ≤ d := by
  have hr : 0 < r := by
    by_contra! hr
    have h₀ := le_antisymm hr h.horiz
    have he := h.sq
    rw [h₀,zero_pow (by decide : 2 ≠ 0),add_zero] at he
    rw [h₀,(sq_eq_sq₀ h.up h.lengths.pos.le).mp he] at hh
    linarith
  apply le_of_mul_le_mul_right _ hr
  linarith only [mul_le_mul_of_nonneg_left h.chord ha,
    mul_le_mul_of_nonneg_right hh h.lengths.base_pos.le,
    mul_le_mul_of_nonneg_right hd.le (sub_nonneg.mpr h.small)]

theorem corner (h' : Cone k z' s) (hh : z*z'+c*r*s ≤ (l^2+k^2-1)/2) :
    rise l * rise k + c * base l * base k ≤ (l^2+k^2-1)/2 := by
  have ha := h.lengths.axial h'.lengths
  have hm : (l^2+k^2-1)/2 < z'*l := by
    rw [mul_comm]
    exact ha.trans_le (mul_le_mul_of_nonneg_left h'.floor h.lengths.pos.le)
  have hi := h.move (B := c*s) h'.up hm (by linarith)
  exact h'.move (H_pos.le.trans h.lengths.low)
    (by linarith [h'.lengths.axial h.lengths]) (by linarith)

end Cone

end Stratum

end Liu.Fold.Align

/-! ## LayerSecant — Polynomial proof of the one-sided angular constraint for two points -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

namespace Stratum
variable {l k u v d z z' c m g α β : ℝ}

theorem quartic (hl : Range l) (hk : Range k) :
    l^4+k^4+l^2*k^2-3+3*(l+k-2)^2 ≤ 6*(l+k-2)*(l^2*k^2) := by
  let u := l+k-2
  have hu : 0 ≤ u := by unfold u;linarith [hl.lo,hk.lo]
  have hu' : u ≤ 0.52 := by unfold u;linarith [hl.hi,hk.hi]
  have hi : 1+u ≤ l*k := by
    unfold u
    nlinarith [mul_nonneg (sub_nonneg.mpr hl.lo) (sub_nonneg.mpr hk.lo)]
  have hj : l^2+k^2 ≤ 1+(1+u)^2 := by
    unfold u
    nlinarith [mul_nonneg (sub_nonneg.mpr hl.lo) (sub_nonneg.mpr hk.lo)]
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ l^2+k^2) hj 2
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+u) hi 2
  rw [mul_pow] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hu
  have h₄ := mul_nonneg (sq_nonneg u) (by nlinarith : 0 ≤ 2+2*u-u^2)
  change l^4+k^4+l^2*k^2-3+3*u^2 ≤ 6*u*(l^2*k^2)
  linarith only [h₁,h₂,h₃,h₄]

theorem high_cos (hl : Range l) (hk : Range k) :
    l^4+k^4-l^2*k^2+3*(rise l-rise k)^2 < 3 := by
  have hd : (rise l-rise k)^2 ≤ (0.26:ℝ)^2 := by
    rw [sq_le_sq,abs_of_pos (by norm_num : (0:ℝ) < 0.26),abs_le]
    constructor <;> linarith [hl.low,hl.high,hk.low,hk.high,hl.hi,hk.hi]
  have hn (x : ℝ) (hx : Range x) : x^4 ≤ (1.5876:ℝ)^2 := by
    rw [show x^4 = (x^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hx.sq.2 _
  rcases le_total (l^2) (k^2) with h|h
  · linarith only [hd,hn k hk,mul_le_mul_of_nonneg_left h (sq_nonneg l)]
  linarith only [hd,hn l hl,mul_le_mul_of_nonneg_right h (sq_nonneg k)]

theorem pair_gap (h : Cone l z r) (h' : Cone k z' s)
    (hg : 0 ≤ g) (hh : 1 ≤ (z-z')^2 + r^2 + s^2 - 2 * cos g * r * s) :
    2*π/3-4*((l-1)+(k-1)) ≤ g := by
  have hl := h.lengths
  have hk := h'.lengths
  have hm := h.corner (c := cos g) h' (by linarith [h.sq,h'.sq])
  have hb : base l * base k = l^2*k^2/3 := by
    rw [base,base,div_mul_div_comm,← pow_two,Real.sq_sqrt (by norm_num)]
  rw [mul_assoc,hb] at hm
  have he : 2*cos g*(l^2*k^2) ≤ l^4+k^4-3+3*(rise l-rise k)^2 := by
    linarith only [hl.height_sq,hk.height_sq,hm]
  have hp : 0 < l^2*k^2 := by have := hl.pos;have := hk.pos;positivity
  apply azimuth_gap hg (by linarith [hl.lo,hk.lo])
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [high_cos hl hk,he]
  apply le_of_mul_le_mul_right _ hp
  linarith only [quartic hl hk,he,hl.diff hk]

end Stratum

end Liu.Fold.Align

/-! ## LayerPolar — Azimuthal coordinates about any unit normal for a one-sided shell -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f : Space} 

def high (p n x : Space) := ⟪n,x-p⟫
def width (p n x : Space) := √(‖p-x‖^2-(high p n x)^2)

theorem polar (p : Space) (hn : ‖n‖ = 1) :
    ∃ θ : Space → ℝ, (∀ x, -π ≤ θ x ∧ θ x ≤ π) ∧
      (∀ x, (high p n x)^2 + (width p n x)^2 = ‖p-x‖^2) ∧
      ∀ x y, ‖x-y‖^2 = (high p n x-high p n y)^2 + (width p n x)^2 + (width p n y)^2
        - 2 * cos (θ x-θ y) * width p n x * width p n y := by
  obtain ⟨F,hF,hl,hr⟩ := Link.Lens.axis (p-n) (p+n)
  have he : ‖p-n-(p+n)‖ = 2 := by
    rw [show p-n-(p+n) = (-2:ℝ) • n by module,norm_smul,hn];norm_num
  rw [he,show (2:ℝ)/2 = 1 by norm_num] at hl hr
  have ha (x : Space) : (F x).1 = high p n x ∧ (F x).1^2+‖(F x).2‖^2 = ‖p-x‖^2 := by
    have h₁ := hF (p-n) x
    have h₂ := hF (p+n) x
    rw [hl,show p-n-x = p-x-n by abel,norm_sub_sq_real,hn] at h₁
    rw [hr,show p+n-x = p-x+n by abel,norm_add_sq_real,hn] at h₂
    simp only [d2,zero_sub,norm_neg] at h₁ h₂
    have hh : ⟪p-x,n⟫ = -high p n x := by
      rw [real_inner_comm n (p-x),high,← inner_neg_right,neg_sub]
    constructor <;> linarith
  have hb (x : Space) : width p n x = ‖(F x).2‖ := by
    rw [width,← (ha x).1,← (ha x).2,add_sub_cancel_left,sqrt_sq (norm_nonneg _)]
  refine ⟨fun a => (Link.Lens.z (F a)).arg,
    fun _ => ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩,fun x => ?_,fun x y => ?_⟩
  · rw [hb,← (ha x).1,(ha x).2]
  rw [← hF x y,Link.Lens.polar,(ha x).1,(ha y).1,hb,hb]

def Admissible (S : Finset Space) (p n : Space) : Prop :=
  ∀ x ∈ S, Cone ‖p-x‖ (high p n x) (width p n x)

theorem Admissible.angle (h : Admissible S p n) (hn : ‖n‖ = 1) (hx : UnitSet S)
    (hc : 2 ≤ S.card) :
    S.card * (2*π/3) - 4*(2*∑ x ∈ S, (‖p-x‖-1)) ≤ 2*π := by
  obtain ⟨θ,hθ,_,hθ'⟩ := polar p hn
  refine Angles.cyclic S θ (fun x => ‖p-x‖-1) (2*π/3) 4 hc hθ ?_
  intro a ha b hb hab g hg he
  apply pair_gap (h _ ha) (h _ hb) hg
  rw [he,← hθ']
  exact hx ha hb hab

end Stratum

end Liu.Fold.Align

/-! ## LayerWeight — One-sided contact weight at most three with equality only for three unit contacts -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f : Space} 

theorem Admissible.total (h : Admissible S p n) (hn : ‖n‖ = 1) (hx : UnitSet S)
    (hw : 3 ≤ ∑ x ∈ S, value p x) :
    S.card = 3 ∧ ∀ x ∈ S, ‖p-x‖ = 1 := by
  have h₁ (x) (hₓ : x ∈ S) : value p x ≤ 1 := kiss_le_one (h _ hₓ).lengths.lo
  have hc : (3:ℝ) ≤ S.card := by
    have he := sum_le_sum h₁
    rw [sum_const,nsmul_eq_mul,mul_one] at he
    exact hw.trans he
  have he : (∑ x ∈ S, (‖p-x‖-1)) = (13/50)*((S.card:ℝ)-∑ x ∈ S, value p x) := by
    have ht (x) (hx : x ∈ S) : ‖p-x‖-1 = (13/50)*(1-value p x) := by
      rw [value,kiss,max_eq_right (by linarith [(h x hx).lengths.hi] :
        0 ≤ (63/50-‖p-x‖)/(13/50))]
      ring
    rw [sum_congr rfl ht,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  have hc' : 3 ≤ S.card := by exact_mod_cast hc
  have ha := h.angle hn hx (by omega)
  rw [he] at ha
  have h₃ : (S.card:ℝ) = 3 := by
    by_contra hh
    have ht := mul_pos (sub_pos.mpr (lt_of_le_of_ne hc (Ne.symm hh))) (sub_pos.mpr pi_gt_d2)
    linarith
  refine ⟨by exact_mod_cast h₃,?_⟩
  have hn' (x) (hx : x ∈ S) : 0 ≤ ‖p-x‖-1 := sub_nonneg.mpr (h _ hx).lengths.lo
  have hz : (∑ x ∈ S, (‖p-x‖-1)) = 0 := le_antisymm (by linarith) (sum_nonneg hn')
  exact fun _ hx => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn').mp hz _ hx)

theorem Admissible.weight (h : Admissible S p n) (hn : ‖n‖ = 1) (hx : UnitSet S) :
    ∑ x ∈ S, value p x ≤ 3 := by
  by_contra! hh
  obtain ⟨hc,he⟩ := h.total hn hx hh.le
  have ht (x) (hx : x ∈ S) : value p x = 1 := by rw [value,he x hx];norm_num [kiss]
  rw [sum_congr rfl ht,sum_const,hc] at hh
  norm_num at hh

end Stratum

end Liu.Fold.Align

/-! ## LayerTriple — Three sites at equality lie at the same height and form an equilateral triangle -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

structure Tri (S : Finset Space) (n : Space) : Prop where
  count : S.card = 3
  unit : ∀ x ∈ S, ‖x‖ = 1
  level : ∀ x ∈ S, ⟪n,x⟫ = H
  dot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x,y⟫ = 1/2
  sum : ∑ x ∈ S, x = (3*H) • n

theorem Admissible.tri (h : Admissible S 0 n) (hn : ‖n‖ = 1) (hx : UnitSet S)
    (hw : 3 ≤ ∑ x ∈ S, value 0 x) : Tri S n := by
  obtain ⟨hc,he⟩ := h.total hn hx hw
  have hu (x) (hx : x ∈ S) : ‖x‖ = 1 := by simpa using he _ hx
  have hz (x) (hx : x ∈ S) : H ≤ ⟪n,x⟫ := by
    simpa [high] using (h _ hx).lengths.low.trans (h _ hx).floor
  let v := ∑ x ∈ S, x
  have hv : 3*H ≤ ⟪n,v⟫ := by
    unfold v
    rw [inner_sum]
    simpa [hc] using sum_le_sum hz
  have hd (x) (hx' : x ∈ S) (y) (hy : y ∈ S) :
      ⟪x,y⟫ ≤ (1/2 : ℝ) + if y = x then 1/2 else 0 := by
    split
    next hyx =>
      rw [hyx,real_inner_self_eq_norm_sq,hu x hx'];norm_num
    next hyx =>
      have h₁ := norm_sub_sq_real x y
      rw [hu x hx',hu y hy] at h₁
      linarith [hx hx' hy (Ne.symm hyx)]
  have row (x) (ha : x ∈ S) : ⟪x,v⟫ ≤ 2 := by
    unfold v
    rw [inner_sum]
    have hh := sum_le_sum (hd x ha)
    rw [sum_add_distrib,sum_const,hc,nsmul_eq_mul,sum_ite_eq',ite_eq_left ha] at hh
    norm_num at hh
    linarith
  have hb : ‖v‖^2 ≤ 6 := by
    have h₁ := sum_le_sum row
    rw [← sum_inner,sum_const,hc,nsmul_eq_mul] at h₁
    change ⟪v,v⟫ ≤ (↑(3:ℕ):ℝ) * 2 at h₁
    rw [real_inner_self_eq_norm_sq] at h₁
    norm_num at h₁
    exact h₁
  have hc' : v = (3*H) • n := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    have h₁ := norm_sub_sq_real v ((3*H) • n)
    rw [real_inner_smul_right,real_inner_comm n v,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,hn] at h₁
    nlinarith only [h₁,H_sq,sq_nonneg ‖v-(3*H) • n‖,hb,mul_le_mul_of_nonneg_left hv H_pos.le]
  have ha : ∀ x ∈ S, ⟪n,x⟫ = H := by
    have hh : (∑ x ∈ S, (⟪n,x⟫-H)) = 0 := by
      rw [sum_sub_distrib,← inner_sum,sum_const,hc,nsmul_eq_mul]
      change ⟪n,v⟫ - (↑(3:ℕ):ℝ)*H = 0
      rw [hc',real_inner_smul_right,real_inner_self_eq_norm_sq,hn];norm_num
    exact fun _ h => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun x h => sub_nonneg.mpr (hz x h))).mp hh _ h)
  refine ⟨hc,hu,ha,?_,hc'⟩
  intro x hx' y hy hne
  have ht : (∑ z ∈ S, ((1/2 : ℝ) + (if z = x then 1/2 else 0)-⟪x,z⟫)) = 0 := by
    rw [sum_sub_distrib,← inner_sum,sum_add_distrib,sum_const,hc,nsmul_eq_mul,sum_ite_eq',
      ite_eq_left hx',show ∑ x ∈ S, x = _ from hc',real_inner_smul_right,real_inner_comm n x,ha x hx']
    norm_num
    linarith [H_sq]
  have hh := (sum_eq_zero_iff_of_nonneg (fun z hz => sub_nonneg.mpr (hd x hx' z hz))).mp ht y hy
  rw [ite_eq_right hne.symm] at hh
  linarith

theorem Tri.dist (h : Tri S n) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    ‖a-b‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_sub_sq_real,h.unit _ ha,h.unit _ hb,
    h.dot _ ha _ hb hne];norm_num

end Stratum

end Liu.Fold.Align

/-! ## LayerBasis — Squared norm in planar coordinates at sixty degrees -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

structure Basis60 (n a b : Space) : Prop where
  unit : ‖n‖ = 1
  fst : ‖a‖ = 1
  snd : ‖b‖ = 1
  diff : ‖a-b‖ = 1
  flat₁ : ⟪n,a⟫ = 0
  flat₂ : ⟪n,b⟫ = 0

theorem Basis60.dot (h : Basis60 n a b) : ⟪a,b⟫ = 1/2 := by
  have hh := norm_sub_sq_real a b
  rw [h.fst,h.snd,h.diff] at hh
  linarith

theorem Basis60.formula (h : Basis60 n a b) (x : Space) :
    3*(‖x‖^2-⟪n,x⟫^2) = 4*(⟪x,a⟫^2+⟪x,b⟫^2-⟪x,a⟫*⟪x,b⟫) := by
  let f := (√3)⁻¹ • ((2:ℝ) • b-a)
  have hc := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have he : ⟪b,a⟫ = 1/2 := (real_inner_comm _ _).trans h.dot
  have hu : ‖f‖ = 1 := by
    unfold f
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      inv_pow,hc,norm_sub_sq_real,norm_smul,h.fst,h.snd,real_inner_smul_left,he]
    norm_num
  have h₁ : ⟪n,f⟫ = 0 := by
    simp only [f,real_inner_smul_right,inner_sub_right,h.flat₁,h.flat₂,mul_zero,sub_zero]
  have h₂ : ⟪a,f⟫ = 0 := by
    rw [show f = (√3)⁻¹ • ((2:ℝ) • b-a) from rfl,real_inner_smul_right,inner_sub_right,
      real_inner_smul_right,h.dot,real_inner_self_eq_norm_sq,h.fst]
    ring
  let w : Fin 3 → Space := ![n,a,f]
  have ho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have h₃ : ⟪a,n⟫ = 0 := (real_inner_comm _ _).trans h.flat₁
    have h₄ : ⟪f,n⟫ = 0 := (real_inner_comm _ _).trans h₁
    have h₅ : ⟪f,a⟫ = 0 := (real_inner_comm _ _).trans h₂
    fin_cases i <;> fin_cases j <;> simp [w,h.unit,h.fst,hu,h.flat₁,h₁,h₂,h₃,h₄,h₅]
  have ht := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin,finrank_euclideanSpace_fin])
  have hv := (OrthonormalBasis.mk ho ht.ge).sum_inner_mul_inner x x
  rw [Fin.sum_univ_three,OrthonormalBasis.coe_mk,real_inner_self_eq_norm_sq] at hv
  change ⟪x,n⟫*⟪n,x⟫+⟪x,a⟫*⟪a,x⟫+⟪x,f⟫*⟪f,x⟫ = _ at hv
  rw [real_inner_comm n x,real_inner_comm x a,real_inner_comm x f,
    ← pow_two ⟪x,f⟫] at hv
  unfold f at hv
  rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,mul_pow,inv_pow,hc] at hv
  linarith only [hv]

theorem hex_max (ha : |A| ≤ t) (hb : |B| ≤ t) (hc : |A-B| ≤ t) :
    A^2+B^2-A*B ≤ t^2 := by
  have ht := (abs_nonneg _).trans ha
  rcases le_total 0 (A*B) with hh|hh
  · rcases le_total (A^2) (B^2) with he|he
    · have hm : A^2 ≤ A*B := by
        apply le_of_sq_le_sq _ hh
        nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg A)]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hb 2,sq_abs B]
    have hm : B^2 ≤ A*B := by
      apply le_of_sq_le_sq _ hh
      nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg B)]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) ha 2,sq_abs A]
  have he := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at he
  linarith

end Stratum

end Liu.Fold.Align

/-! ## LayerRing — The six-neighbor ring bounds the elevation of every other positive-weight site -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

structure Hex (T : Finset Space) (n : Space) : Prop where
  card : T.card = 6
  unit : ∀ x ∈ T, ‖x‖ = 1
  flat : ∀ x ∈ T, ⟪n,x⟫ = 0
  neg : ∀ x ∈ T, -x ∈ T
  axes : ∃ a ∈ T, ∃ b ∈ T, a-b ∈ T ∧ Basis60 n a b

def belt (S : Finset Space) (n : Space) := S.filter fun x => ⟪n,x⟫ = 0
def above (S : Finset Space) (n : Space) := S.filter fun x => 0 < ⟪n,x⟫

structure Shell (S : Finset Space) : Prop where
  sep : UnitSet S
  range : ∀ x ∈ S, Range ‖x‖
  sum : ∑ x ∈ S, value 0 x = 12

theorem Hex.axis_unit (h : Hex T n) : ‖n‖ = 1 := by
  obtain ⟨a,_,b,_,_,hh⟩ := h.axes
  exact hh.unit

theorem Hex.reverse (h : Hex T n) : Hex T (-n) := by
  obtain ⟨a,ha,b,hb,hab,k⟩ := h.axes
  refine ⟨h.card,h.unit,fun x hx => by rw [inner_neg_left,h.flat _ hx,neg_zero],
    h.neg,a,ha,b,hb,hab,?_,k.fst,k.snd,k.diff,?_,?_⟩
  · rw [norm_neg,k.unit]
  · rw [inner_neg_left,k.flat₁,neg_zero]
  rw [inner_neg_left,k.flat₂,neg_zero]

theorem Hex.bound (h : Hex T n) (hs : T ⊆ S) (hu : UnitSet S)
    (hx : x ∈ S) (hn : x ∉ T) (ha : a ∈ T) : |⟪x,a⟫| ≤ ‖x‖^2/2 := by
  have he (b) (hb : b ∈ T) : ⟪x,b⟫ ≤ ‖x‖^2/2 := by
    have hh := norm_sub_sq_real x b
    rw [h.unit _ hb] at hh
    linarith [hu hx (hs hb) (fun e => hn (e.symm ▸ hb))]
  have hh := he _ (h.neg _ ha)
  rw [inner_neg_right] at hh
  exact abs_le.mpr ⟨by linarith,he _ ha⟩

theorem Hex.width_sq (h : Hex T n) (hs : T ⊆ S) (hu : UnitSet S)
    (hx : x ∈ S) (hn : x ∉ T) : ‖x‖^2-⟪n,x⟫^2 ≤ (base ‖x‖)^2 := by
  obtain ⟨a,ha,b,hb,hab,h₀⟩ := h.axes
  have hh := h.bound hs hu hx hn hab
  rw [inner_sub_right] at hh
  have hd := hex_max (h.bound hs hu hx hn ha) (h.bound hs hu hx hn hb) hh
  rw [base_sq]
  linarith only [h₀.formula x,hd]

theorem Hex.belt (h : Hex T n) (hs : T ⊆ S) (hu : Shell S) : belt S n = T := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    by_contra hn
    have ht := h.width_sq hs hu.sep hx hn
    rw [he,base_sq] at ht
    have hh := (hu.range x hx).height_sq
    have hl := H_pos.trans_le (hu.range x hx).low
    nlinarith only [ht,hh,sq_pos_of_pos hl]
  exact fun hx => mem_filter.mpr ⟨hs hx,h.flat x hx⟩

theorem Hex.side (h : Hex T n) (hs : T ⊆ S) (hu : Shell S) :
    Admissible (above S n) 0 n := by
  intro x hx
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  have hn : x ∉ T := fun he => hi.ne' (h.flat x he)
  obtain ⟨_,_,hz,_⟩ := polar 0 h.axis_unit
  refine ⟨by simpa using hu.range x hx,by simpa [high] using hi.le,
    Real.sqrt_nonneg _,hz _,?_⟩
  rw [width,high,sub_zero,zero_sub,norm_neg]
  exact (Real.sqrt_le_iff.mpr ⟨(hu.range _ hx).base_pos.le,h.width_sq hs hu.sep hx hn⟩)

end Stratum

end Liu.Fold.Align

/-! ## LayerSides — The ring excludes crowded shells and forces equilateral triangles on both sides -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

structure Stack (S : Finset Space) (n : Space) : Prop where
  shell : Shell S
  ring : Hex (belt S n) n
  upper : Tri (above S n) n
  lower : Tri (above S (-n)) (-n)

theorem split_total (S : Finset Space) (n : Space) (w : Space → ℝ) :
    (∑ x ∈ belt S n, w x) + (∑ x ∈ above S n, w x) +
      (∑ x ∈ above S (-n), w x) = ∑ x ∈ S, w x := by
  unfold belt above
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [inner_neg_left]
  rcases lt_trichotomy ⟪n,x⟫ 0 with h|h|h
  · simp [h.ne,h.not_gt,h]
  · simp [h]
  simp [h.ne',h,h.not_gt]

theorem Hex.stack (h : Hex T n) (hs : T ⊆ S) (hu : Shell S) : Stack S n := by
  have hb := h.belt hs hu
  have hh := split_total S n (value 0)
  rw [hu.sum,hb] at hh
  have hv (x) (hx : x ∈ T) : value 0 x = 1 := by
    rw [value,zero_sub,norm_neg,h.unit _ hx];norm_num [kiss]
  rw [sum_congr rfl hv,sum_const,h.card,nsmul_eq_mul] at hh
  have h₁ := h.side hs hu
  have h₂ := h.reverse.side hs hu
  have hv' (d : Space) : UnitSet (above S d) :=
    fun _ ha _ hb hn => hu.sep (mem_filter.mp ha).1 (mem_filter.mp hb).1 hn
  have hl := h₁.weight h.axis_unit (hv' _)
  have hr := h₂.weight h.reverse.axis_unit (hv' _)
  norm_num at hh
  exact ⟨hu,hb.symm ▸ h,h₁.tri h.axis_unit (hv' _) (by linarith),
    h₂.tri h.reverse.axis_unit (hv' _) (by linarith)⟩

theorem belt_neg (S : Finset Space) (n : Space) : belt S (-n) = belt S n := by
  ext x;simp [belt]

theorem Stack.rev (h : Stack S n) : Stack S (-n) :=
  ⟨h.shell,by rw [belt_neg];exact h.ring.reverse,h.lower,by rw [neg_neg];exact h.upper⟩

theorem split_member (n : Space) (hx : x ∈ S) :
    x ∈ belt S n ∨ x ∈ above S n ∨ x ∈ above S (-n) := by
  rcases lt_trichotomy ⟪n,x⟫ 0 with h|h|h
  · exact .inr (.inr (mem_filter.mpr ⟨hx,by rw [inner_neg_left];linarith⟩))
  · exact .inl (mem_filter.mpr ⟨hx,h⟩)
  exact .inr (.inl (mem_filter.mpr ⟨hx,h⟩))

theorem Stack.contacts (h : Stack S n) (hx : x ∈ S) : ‖x‖ = 1 := by
  rcases split_member n hx with hh|hh|hh
  · exact h.ring.unit x hh
  · exact h.upper.unit x hh
  exact h.lower.unit x hh

theorem Stack.twelve (h : Stack S n) : S.card = 12 := by
  have hh := split_total S n (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,h.ring.card,h.upper.count,h.lower.count] at hh
  norm_num at hh
  exact_mod_cast hh.symm

end Stratum

end Liu.Fold.Align

/-! ## LayerDots — Constraining the three projected vertices to a half-unit lattice -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

theorem Tri.expand (h : Tri S n) :
    ∃ x y z : Space, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S ∧
      S = {x,y,z} ∧ x+y+z = (3*H) • n := by
  obtain ⟨x,y,z,h₁,h₂,h₃,he⟩ := card_eq_three.mp h.count
  have hh := h.sum
  rw [he,sum_insert (by simp [h₁,h₂]),sum_insert (by simp [h₃]),sum_singleton,← add_assoc] at hh
  exact ⟨x,y,z,h₁,h₂,h₃,by simp [he],by simp [he],by simp [he],he,hh⟩

theorem Tri.frame (h : Tri S n) (hn : ‖n‖ = 1) (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    Basis60 n (x-y) (x-z) := by
  refine ⟨hn,h.dist hx hy h₁,h.dist hx hz h₂,?_,?_,?_⟩
  · rw [sub_sub_sub_cancel_left,h.dist hz hy h₃.symm]
  · rw [inner_sub_right,h.level x hx,h.level y hy,sub_self]
  rw [inner_sub_right,h.level x hx,h.level z hz,sub_self]

theorem tri_algebra (h : A+B+C = 0)
    (hs : 3 = 4*((A-B)^2+(A-C)^2-(A-B)*(A-C)))
    (ha : |A| ≤ 1/2) (hb : |B| ≤ 1/2) (hc : |C| ≤ 1/2) :
    (A = 1/2 ∨ B = 1/2 ∨ C = 1/2) ∧
    (A = -(1/2) ∨ B = -(1/2) ∨ C = -(1/2)) := by
  have h₂ : A*B+B*C+C*A = -(1/4) := by
    have ht : (A+B+C)^2 = 0 := by rw [h];norm_num
    linarith
  obtain ⟨a₁,a₂⟩ := abs_le.mp ha
  obtain ⟨b₁,b₂⟩ := abs_le.mp hb
  obtain ⟨c₁,c₂⟩ := abs_le.mp hc
  let f := (1/2-A)*(1/2-B)*(1/2-C)
  let g := (1/2+A)*(1/2+B)*(1/2+C)
  have hf : 0 ≤ f := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hg : 0 ≤ g := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have he : f+g = 0 := by unfold f g;linarith only [h₂]
  have hf' : f = 0 := by linarith
  have hg' : g = 0 := by linarith
  unfold f at hf'
  unfold g at hg'
  simp only [mul_eq_zero] at hf' hg'
  constructor
  · rcases hf' with (h'|h')|h'
    · left;linarith
    · right;left;linarith
    right;right;linarith
  rcases hg' with (h'|h')|h'
  · left;linarith
  · right;left;linarith
  right;right;linarith

end Stratum

end Liu.Fold.Align

/-! ## LayerIdentify — The equatorial hexagon as the directed edges of either equilateral triangle -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

def diffs (T : Finset Space) := T.offDiag.image fun ab => ab.1-ab.2

theorem mem_diffs : x ∈ diffs T ↔ ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ x = a-b := by
  simp only [diffs,mem_image,Prod.exists,mem_offDiag]
  constructor
  · rintro ⟨a,b,⟨ha,hb,hn⟩,he⟩
    exact ⟨a,ha,b,hb,hn,he.symm⟩
  rintro ⟨a,ha,b,hb,hn,he⟩
  exact ⟨a,b,⟨ha,hb,hn⟩,he.symm⟩

theorem Tri.edge (h : Tri T n) (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hz : ⟪n,p⟫ = 0)
    (hd : ∀ t ∈ T, |⟪p,t⟫| ≤ 1/2) : p ∈ diffs T := by
  obtain ⟨x,y,z,h₁,h₂,h₃,hx,hy,hz',_,hs⟩ := h.expand
  have hf := (h.frame hn hx hy hz' h₁ h₂ h₃).formula p
  rw [hp,hz,inner_sub_right,inner_sub_right] at hf
  have he : ⟪p,x⟫+⟪p,y⟫+⟪p,z⟫ = 0 := by
    rw [← inner_add_right,← inner_add_right,hs,real_inner_smul_right,real_inner_comm n p,hz,mul_zero]
  obtain ⟨ha,hb⟩ := tri_algebra he (by linarith only [hf]) (hd x hx) (hd y hy) (hd z hz')
  have hi : ∃ a ∈ T, ⟪p,a⟫ = 1/2 := by
    rcases ha with ha|ha|ha
    · exact ⟨x,hx,ha⟩
    · exact ⟨y,hy,ha⟩
    exact ⟨z,hz',ha⟩
  have hj : ∃ b ∈ T, ⟪p,b⟫ = -(1/2) := by
    rcases hb with hb|hb|hb
    · exact ⟨x,hx,hb⟩
    · exact ⟨y,hy,hb⟩
    exact ⟨z,hz',hb⟩
  obtain ⟨a,ha,ha'⟩ := hi
  obtain ⟨b,hb,hb'⟩ := hj
  have hn' : a ≠ b := by rintro rfl;linarith
  refine mem_diffs.mpr ⟨a,ha,b,hb,hn',sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))⟩
  rw [norm_sub_sq_real,hp,h.dist ha hb hn',inner_sub_right,ha',hb']
  norm_num

theorem Stack.edges (h : Stack S n) : belt S n = diffs (above S n) := by
  apply eq_of_subset_of_card_le
  · intro p hp
    apply h.upper.edge h.ring.axis_unit (h.ring.unit _ hp) (h.ring.flat _ hp)
    intro x hx
    have hn : x ∉ belt S n := fun hh => (mem_filter.mp hx).2.ne' (h.ring.flat x hh)
    have he := h.ring.bound (filter_subset ..) h.shell.sep (mem_filter.mp hx).1 hn hp
    rw [h.upper.unit _ hx,one_pow,real_inner_comm p x] at he
    exact he
  · refine card_image_le.trans ?_
    rw [offDiag_card,h.upper.count,h.ring.card]

theorem Stack.edge (h : Stack S n) (ha : a ∈ above S n) (hb : b ∈ above S n)
    (hne : a ≠ b) : a-b ∈ belt S n := by
  rw [h.edges]
  exact mem_diffs.mpr ⟨a,ha,b,hb,hne,rfl⟩

end Stratum

end Liu.Fold.Align
