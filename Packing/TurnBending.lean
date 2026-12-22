module

public import Packing.TurnPieces
public import Packing.SingleLevel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology

/-! ## TurnAxes — Frame and signed parameter for an equidistant line -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob

open LensArea LensArea.Frame

structure Axes (a b n e f : Space) (s m : ℝ)  : Prop extends Frame a n e f s m where
  eqn : s^2+m^2 = 1
  unit_n : ‖n‖ = 1
  unit_b : ‖b‖ = 1
  diff : a-b = (2*s) • n
  ne : a ≠ b

theorem axes (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (he : a ≠ b)
    (hz : ⟪z,a⟫ = 1) (hz' : ⟪z,b⟫ = 1) :
    ∃ n e f s m, Axes a b n e f s m := by
  have hl : -1 < ⟪a,b⟫ := by
    have hn : a ≠ -b := by
      intro h;rw [h,inner_neg_right,hz'] at hz;norm_num at hz
    have h := gap ha (by rw [norm_neg,hb] : ‖-b‖ = 1) hn
    rw [inner_neg_right] at h;linarith
  have hu := gap ha hb he
  let s := √((1-⟪a,b⟫)/2)
  let m := √((1+⟪a,b⟫)/2)
  let n := (2*s)⁻¹ • (a-b)
  have hs : 0 < s := sqrt_pos.mpr (by linarith)
  have hm : 0 < m := sqrt_pos.mpr (by linarith)
  have hs' : s^2 = (1-⟪a,b⟫)/2 := sq_sqrt (by linarith)
  have hm' : m^2 = (1+⟪a,b⟫)/2 := sq_sqrt (by linarith)
  have h₁ : ‖a-b‖ = 2*s := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),norm_sub_sq_real,ha,hb]
    linarith
  have hn : ‖n‖ = 1 := by
    unfold n;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),h₁,inv_mul_cancel₀ (by positivity)]
  have h₂ : ⟪a,n⟫ = s := by
    unfold n;rw [real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,ha]
    field_simp;linarith
  obtain ⟨e,f,k⟩ := make_frame ha hn hs hm h₂ (by linarith)
  exact ⟨n,e,f,s,m,k,by linarith,hn,hb,(smul_inv_smul₀ (by positivity : 2*s ≠ 0) _).symm,he⟩

def point (a e f : Space) (s m k : ℝ) := a + (s/m) • (e+k • f)

theorem point_neg (a e f : Space) (s m k : ℝ) : point a e (-f) s m k = point a e f s m (-k) := by
  simp [point]

namespace Axes
variable (H : Axes a b n e f s m)
include H

theorem rev : Axes a b n e (-f) s m :=
  ⟨H.toFrame.other,H.eqn,H.unit_n,H.unit_b,H.diff,H.ne⟩

theorem normal (u : Space) : ⟪u,a⟫-⟪u,b⟫ = 2*s*⟪u,n⟫ := by
  rw [← inner_sub_right,H.diff,real_inner_smul_right]

theorem left (k : ℝ) : ⟪point a e f s m k,a⟫ = 1 := by
  rw [real_inner_comm,point,inner_add_right,real_inner_self_eq_norm_sq,H.axis,
    real_inner_smul_right,inner_add_right,real_inner_smul_right,H.ae,H.af];ring

theorem eastward (k : ℝ) : ⟪point a e f s m k,e⟫ = s/m := by
  rw [point,inner_add_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,H.east,H.ae,real_inner_comm e f,H.ef];ring

theorem northward (k : ℝ) : ⟪point a e f s m k,f⟫ = (s/m)*k := by
  rw [point,inner_add_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,H.north,H.af,H.ef];ring

theorem right (k : ℝ) : ⟪point a e f s m k,b⟫ = 1 := by
  have h := H.normal (point a e f s m k)
  rw [H.cut_coord,H.left,H.eastward,mul_div_cancel₀ _ H.mp.ne'] at h
  linarith

theorem orth : ⟪f,b⟫ = 0 := by
  have h := H.normal f
  rw [H.cut_coord,real_inner_comm a f,H.af,real_inner_comm e f,H.ef] at h;linarith

theorem param (ha : ⟪z,a⟫ = 1) (hb : ⟪z,b⟫ = 1) (hf : ⟪z,f⟫ = (s/m)*k) :
    z = point a e f s m k := by
  obtain ⟨i,hi⟩ := on_line (u := z-point a e f s m k) ha hb H.ne
    (show f ≠ 0 by intro h;have := H.north;simp [h] at this)
    ((real_inner_comm a f).trans H.af) H.orth
    (by rw [inner_sub_left,ha,H.left,sub_self]) (by rw [inner_sub_left,hb,H.right,sub_self])
  have hh := congrArg (fun u => ⟪u,f⟫) hi
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,H.north,inner_sub_left,hf,H.northward,
    sub_self,one_pow,mul_one] at hh
  exact sub_eq_zero.mp (by rw [← hi,hh,zero_smul])

theorem sq (k : ℝ) : m^2*‖point a e f s m k‖^2 = 1 + (s*k)^2 := by
  have hm := H.mp
  rw [point,norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_add_sq_real,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,H.axis,H.east,H.north,
    real_inner_smul_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,H.ae,H.af,H.ef]
  field_simp
  linarith [H.eqn]


theorem within (ht : 0 < t) (hl : t ≤ m) (k : ℝ) :
    t*‖point a e f s m k‖ ≤ 1 ↔ |k| ≤ reach s m t := by
  have hp : 0 ≤ reach s m t := div_nonneg (sqrt_nonneg _) (mul_pos H.sp ht).le
  rw [← sq_le_sq₀ (by positivity) zero_le_one,← sq_le_sq₀ (abs_nonneg _) hp,sq_abs,
    reach_sq H.sp ht hl,le_div_iff₀ (pow_pos (mul_pos H.sp ht) 2),
    ← mul_le_mul_iff_right₀ (pow_pos H.mp 2)]
  constructor <;> intro h <;> linarith only [h,congrArg (fun u => t^2*u) (H.sq k)]

theorem inside (ht : 0 < t) (hk : t*‖point a e f s m k‖ < 1) :
    t < m ∧ |k| < reach s m t := by
  have ha := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hk (by positivity) (n := 2) (by decide))
    (pow_pos H.mp 2)
  have he : t^2*(1+(s*k)^2) < m^2 := by
    linarith only [ha,congrArg (fun u => t^2*u) (H.sq k)]
  have h₁ : t < m := lt_of_pow_lt_pow_left₀ 2 H.mp.le (by nlinarith [sq_nonneg (t*s*k)])
  have hp : 0 ≤ reach s m t := div_nonneg (sqrt_nonneg _) (mul_pos H.sp ht).le
  refine ⟨h₁,?_⟩
  rw [← sq_lt_sq₀ (abs_nonneg _) hp,sq_abs,reach_sq H.sp ht h₁.le,
    lt_div_iff₀ (pow_pos (mul_pos H.sp ht) 2)]
  linarith only [he]

end Axes
end Liu.Link.Bend

/-! ## TurnSlice — Exact area of an asymmetric sector after removing a spherical triangle -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob

open LensArea LensArea.Frame

namespace Axes
variable (H : Axes a b n e f s m)
include H


theorem sides' (k l : ℝ) :
    ⟪side e f k,side e (-f) l⟫ = -cos (k+l) := by
  rw [side,side,inner_add_left,inner_add_right,inner_add_right]
  simp only [real_inner_smul_left,real_inner_smul_right,inner_neg_right,
    real_inner_self_eq_norm_sq,H.east,H.north,H.ef,real_inner_comm e f,cos_add]
  ring

theorem angles (h : 0 < k+l) :
    arccos ⟪side e f (arctan k),side e (-f) (arctan l)⟫ = π - (arctan k + arctan l) := by
  have h₁ := arctan_strictMono (show -k < l by linarith)
  rw [arctan_neg] at h₁
  rw [H.sides',← cos_pi_sub,arccos_cos (by linarith [arctan_lt_pi_div_two k,arctan_lt_pi_div_two l]) (by linarith)]

omit H in
theorem side_bound (k : ℝ) :
    ⟪u,side e f (arctan k)⟫ ≤ 0 ↔ ⟪u,f⟫ ≤ k*⟪u,e⟫ := by
  simpa using (side_iff (e := e) (f := f) (x := k) (u := u) zero_lt_one)

omit H in
theorem side_expand (h : 0 < k+l) (hk : k ≤ d) (hl : l ≤ d)
    (hu : ⟪u,side e f (arctan k)⟫ ≤ 0) (hu' : ⟪u,side e (-f) (arctan l)⟫ ≤ 0) :
    ⟪u,side e f (arctan d)⟫ ≤ 0 ∧ ⟪u,side e (-f) (arctan d)⟫ ≤ 0 := by
  rw [side_bound] at hu
  rw [side_bound,inner_neg_right] at hu'
  have he : 0 ≤ ⟪u,e⟫ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (k+l)*⟪u,e⟫) h
  rw [side_bound,side_bound,inner_neg_right]
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right hk he),hu'.trans (mul_le_mul_of_nonneg_right hl he)⟩

theorem tri_sub (ht : 0 < t) (hm : t < m) (h : 0 < k+l)
    (hk : k ≤ reach s m t) (hl : l ≤ reach s m t) :
    sector n (side e f (arctan k)) (side e (-f) (arctan l)) 0 ⊆
    sector a (side e f (arctan k)) (side e (-f) (arctan l)) t := by
  have hh : 0 < √(m^2-t^2)/s := div_pos (sqrt_pos.mpr (by nlinarith)) H.sp
  have he : ((√(m^2-t^2)/s)^2+t^2)*s^2 = (1-t^2)*m^2 := by
    rw [div_pow,sq_sqrt (by nlinarith),add_mul,div_mul_cancel₀ _ (pow_pos H.sp 2).ne']
    linarith only [congrArg (fun x => t^2*x) H.eqn]
  rintro u ⟨hu,hb,hd,hn⟩
  have h' := side_expand h hk hl hb hd
  rw [reach,div_mul_eq_div_div] at h'
  exact ⟨hu,hb,hd,(H.triangle_subset ht hh he (show u ∈ cone n e f (arctan (√(m^2-t^2)/s/t)) 0 from
    ⟨hu,h'.1,h'.2,hn⟩)).2.2.2⟩

theorem slice (ht : 0 < t) (ht' : t ≤ 1) (hm : t < m) (h : 0 < k+l)
    (hk : k ≤ reach s m t) (hl : l ≤ reach s m t) :
    4*π*angular.real (sector a (side e f (arctan k)) (side e (-f) (arctan l)) t ∩
      {u | ⟪u,n⟫ ≤ 0}) = charge m t k + charge m t l := by
  let B := side e f (arctan k)
  let D := side e (-f) (arctan l)
  have he : sector a B D t ∩ {u | ⟪u,n⟫ ≤ 0} =ᵐ[angular]
      sector a B D t \ sector n B D 0 := by
    filter_upwards [Polar.nontie H.unit_n] with u hu
    change (_ ∧ ⟪u,n⟫ ≤ 0) ↔ (_ ∧ ¬ _)
    refine and_congr_right fun h₁ => ⟨fun h₂ h₃ => hu (h₂.antisymm h₃.2.2.2),
      fun h₂ => le_of_not_ge fun h₃ => h₂ ⟨h₁.1,h₁.2.1,h₁.2.2.1,h₃⟩⟩
  rw [measureReal_congr he,measureReal_sdiff (H.tri_sub ht hm h hk hl) (sector_meas ..),mul_sub,
    sector_area H.axis (H.side_axis _) (H.other.side_axis _) ht.le ht',mul_left_comm,
    triangle_area H.axis (H.side_unit _) (H.other.side_unit _),H.angles h,
    real_inner_comm a (side e (-f) _),H.other.side_axis,H.side_axis,neg_zero,arccos_zero,
    triangle_area H.unit_n (H.side_unit _) (H.other.side_unit _),H.angles h,
    real_inner_comm n (side e (-f) _),H.other.side_cut,H.side_cut,arccos_neg,arccos_neg]
  unfold charge Bend.phase;ring

end Axes
end Liu.Link.Bend

/-! ## TurnWindow — Converting planar half-space cuts to longitude intervals -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob

open LensArea LensArea.Frame

def Window (V : Finset Space) (a e f : Space) (s m t k l : ℝ) :=
  0 < k+l ∧ k ≤ reach s m t ∧ l ≤ reach s m t ∧
    ∀ i, (Good V (point a e f s m i) ∧ |i| ≤ reach s m t) ↔ i ≤ k ∧ -i ≤ l

namespace Axes
variable (H : Axes a b n e f s m)
include H

theorem sign : 0 ≤ ⟪u,slope a b⟫ ↔ ⟪u,n⟫ ≤ 0 := by
  rw [slope,real_inner_smul_right,inner_sub_right,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr (sub_pos.mpr (gap H.axis H.unit_b H.ne))),
    sub_nonneg,← sub_nonpos,H.normal,← mul_le_mul_iff_right₀ (show 0 < 2*s by linarith [H.sp]) (b := ⟪u,n⟫) (c := 0),mul_zero]

theorem lift_param (hp : 0 < ⟪u,a⟫ + ⟪u,slope a b⟫) :
    0 < ⟪u,e⟫ ∧ liftPt a u ⟪u,slope a b⟫ = point a e f s m (⟪u,f⟫/⟪u,e⟫) := by
  let z := liftPt a u ⟪u,slope a b⟫
  let D := ⟪u,a⟫ + ⟪u,slope a b⟫
  have h₁ : ⟪z,a⟫ = 1 := lift_left H.axis hp
  have h₂ : ⟪z,b⟫ = 1 := (lift_right H.axis H.unit_b H.ne hp).mpr rfl
  have h₃ := H.normal z
  rw [H.cut_coord,h₁,h₂,sub_self] at h₃
  have h₄ := (mul_eq_zero.mp h₃.symm).resolve_left (mul_pos (by norm_num) H.sp).ne'
  have h₅ : D⁻¹ * ⟪u,e⟫ = s/m := by
    have he : ⟪z,e⟫ = s/m := (eq_div_iff H.mp.ne').mpr (by linarith)
    unfold z liftPt at he
    rwa [real_inner_smul_left,inner_add_left,real_inner_smul_left,H.ae,mul_zero,add_zero] at he
  have h₆ := pos_of_mul_pos_right (h₅.trans_gt (div_pos H.sp H.mp)) (inv_pos.mpr hp).le
  refine ⟨h₆,H.param h₁ h₂ ?_⟩
  rw [liftPt,real_inner_smul_left,inner_add_left,real_inner_smul_left,H.af,mul_zero,add_zero,← h₅]
  unfold D;field_simp

theorem lift_ball (ht : 0 < cos r) (hu : u ∈ disk a r) (hl : 0 ≤ l) :
    cos r*‖liftPt a u l‖ ≤ 1 := by
  have hp := add_pos_of_pos_of_nonneg (ht.trans_le hu.2) hl
  rw [liftPt,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← mul_assoc,
    mul_comm (cos r),mul_assoc,inv_mul_le_iff₀ hp,mul_one]
  have h := norm_add_le u (l • a)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl,H.axis,unit_norm hu.1,mul_one] at h
  exact (mul_le_mul_of_nonneg_left h ht.le).trans (by
    linarith [mul_le_mul_of_nonneg_right (cos_le_one r) hl,show cos r ≤ ⟪u,a⟫ from hu.2])

theorem window_cost (hv : Unit V) (ha : a ∈ V) (ht : 0 < cos r) (hm : cos r < m)
    (hw : Window V a e f s m (cos r) k l) :
    cost V (a,b) r = charge m (cos r) k + charge m (cos r) l := by
  obtain ⟨hh,hk,hl,hg⟩ := hw
  have he : loss V a b r = sector a (side e f (arctan k)) (side e (-f) (arctan l)) (cos r) ∩
      {u | ⟪u,n⟫ ≤ 0} := by
    ext u
    have aux : u ∈ disk a r → ⟪u,n⟫ ≤ 0 →
        (u ∈ loss V a b r ↔ ⟪u,side e f (arctan k)⟫ ≤ 0 ∧
          ⟪u,side e (-f) (arctan l)⟫ ≤ 0) := by
      intro hu hn
      have h₁ := H.sign.mpr hn
      have hp := add_pos_of_pos_of_nonneg (ht.trans_le hu.2) h₁
      obtain ⟨h₂,h₃⟩ := H.lift_param hp
      have h₄ := H.lift_ball ht hu h₁
      rw [h₃,H.within ht hm.le] at h₄
      change (_ ∧ ∀ c ∈ V, ⟪u,slope a c⟫ ≤ ⟪u,slope a b⟫) ↔ _
      rw [and_iff_right hu,← lift_good hv ha h₁ hp,h₃,side_bound,side_bound,inner_neg_right,
        ← div_le_iff₀ h₂,← div_le_iff₀ h₂,neg_div,← hg,and_iff_left h₄]
    constructor
    · intro h
      have hn := h.2 a ha
      rw [slope_self,inner_zero_right,H.sign] at hn
      obtain ⟨h₁,h₂⟩ := (aux h.1 hn).mp h
      exact ⟨⟨h.1.1,h₁,h₂,h.1.2⟩,hn⟩
    rintro ⟨⟨hu,h₁,h₂,ht⟩,hn⟩
    exact (aux ⟨hu,ht⟩ hn).mpr ⟨h₁,h₂⟩
  change 4*π*angular.real (loss V a b r) = _
  rw [he];exact H.slice ht (cos_le_one _) hm hh hk hl

end Axes
end Liu.Link.Bend

/-! ## TurnStop — First fixed obstruction on an oriented line and the two endpoints -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob

open LensArea LensArea.Frame

def Stop (V : Finset Space) (a e f : Space) (s m t k : ℝ) :=
  Good V (point a e f s m k) ∧ k ≤ reach s m t ∧
    ∀ i, Good V (point a e f s m i) → i ≤ reach s m t → i ≤ k

theorem delta (a e f c : Space) (s m i j : ℝ) :
    ⟪point a e f s m i,c⟫ = ⟪point a e f s m j,c⟫ + (i-j)*(s/m*⟪f,c⟫) := by
  simp only [point,inner_add_left,real_inner_smul_left];ring

theorem between {i j : ℝ} (hi : Good V (point a e f s m i))
    (hj : Good V (point a e f s m j)) (h₁ : i ≤ k) (h₂ : k ≤ j) :
    Good V (point a e f s m k) := by
  intro c hc
  rcases le_total (s/m*⟪f,c⟫) 0 with h|h
  · rw [delta a e f c s m k i]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) h)).trans
      (hi c hc)
  rw [delta a e f c s m k j]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂) h)).trans
    (hj c hc)

theorem stops (hk : Stop V a e f s m t k) (hl : Stop V a e (-f) s m t l)
    (h : 0 < k+l) : Window V a e f s m t k l := by
  refine ⟨h,hk.2.1,hl.2.1,fun i => ?_⟩
  rw [abs_le]
  constructor
  · rintro ⟨hg,h₁,h₂⟩
    exact ⟨hk.2.2 _ hg h₂,hl.2.2 _ (by rw [point_neg,neg_neg];exact hg) (by linarith)⟩
  rintro ⟨h₁,h₂⟩
  have hg := hl.1
  rw [point_neg] at hg
  exact ⟨between hg hk.1 (by linarith) h₁,by linarith [hl.2.1],h₁.trans hk.2.1⟩

namespace Axes
variable (H : Axes a b n e f s m)
include H

theorem realize (ha : ⟪z,a⟫ = 1) (hb : ⟪z,b⟫ = 1) :
    ∃ i, z = point a e f s m i :=
  ⟨⟪z,f⟫/(s/m),H.param ha hb (mul_div_cancel₀ _ (div_pos H.sp H.mp).ne').symm⟩

theorem barrier (h : Good V (point a e f s m d)) (he : face V (point a e f s m d) = {a,b}) :
    (∀ i, d ≤ i → Good V (point a e f s m i)) ∨
    ∃ k, d < k ∧ Good V (point a e f s m k) ∧
      (∀ i, Good V (point a e f s m i) → i ≤ k) ∧ point a e f s m k ∈ nodes V ∧
      Out V (point a e f s m k) a b (-f) := by
  let T := V.filter fun c => 0 < ⟪f,c⟫
  let g := fun c => d+(1-⟪point a e f s m d,c⟫)/(s/m*⟪f,c⟫)
  have ha := (mem_face.mp (show a ∈ face V (point a e f s m d) by rw [he];simp)).1
  have hb := (mem_face.mp (show b ∈ face V (point a e f s m d) by rw [he];simp)).1
  have hlo : ∀ c ∈ T, d < g c ∧ c ≠ a ∧ c ≠ b := by
    intro c hc
    obtain ⟨hc,hp⟩ := mem_filter.mp hc
    have h₁ : c ≠ a := by rintro rfl;rw [real_inner_comm,H.af] at hp;exact lt_irrefl _ hp
    have h₂ : c ≠ b := by rintro rfl;rw [H.orth] at hp;exact lt_irrefl _ hp
    have hl : ⟪point a e f s m d,c⟫ < 1 := (h c hc).lt_of_ne (by
      intro h'
      have hh := mem_face.mpr ⟨hc,h'⟩
      simp [he,h₁,h₂] at hh)
    exact ⟨lt_add_of_pos_right _ (div_pos (sub_pos.mpr hl)
      (mul_pos (div_pos H.sp H.mp) hp)),h₁,h₂⟩
  have bound : ∀ i, d ≤ i → (∀ c ∈ T, i ≤ g c) → Good V (point a e f s m i) := by
    intro i hi hh c hc
    rw [delta a e f c s m i d]
    by_cases hp : 0 < ⟪f,c⟫
    · have h₁ : i-d ≤ (1-⟪point a e f s m d,c⟫)/(s/m*⟪f,c⟫) :=
        sub_le_iff_le_add'.mpr (hh _ (mem_filter.mpr ⟨hc,hp⟩))
      linarith only [(le_div_iff₀ (mul_pos (div_pos H.sp H.mp) hp)).mp h₁]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi)
      (mul_nonpos_of_nonneg_of_nonpos (div_pos H.sp H.mp).le (le_of_not_gt hp)))).trans (h _ hc)
  rcases T.eq_empty_or_nonempty with ht|ht
  · exact Or.inl (fun i hi => bound i hi (by simp [ht]))
  obtain ⟨c,hc,hm⟩ := T.exists_min_image g ht
  obtain ⟨h₀,h₁,h₂⟩ := hlo _ hc
  obtain ⟨hc',hp⟩ := mem_filter.mp hc
  have hn := mul_pos (div_pos H.sp H.mp) hp
  have hg := bound _ h₀.le hm
  have ht : ∀ i, Good V (point a e f s m i) → i ≤ g c := by
    intro i hi
    have hh := hi _ hc'
    rw [delta a e f c s m i d] at hh
    exact sub_le_iff_le_add'.mp ((le_div_iff₀ hn).mpr (by linarith))
  have ha' := mem_face.mpr ⟨ha,H.left (g c)⟩
  have hb' := mem_face.mpr ⟨hb,H.right (g c)⟩
  have hc'' : c ∈ face V (point a e f s m (g c)) := by
    refine mem_face.mpr ⟨hc',?_⟩
    rw [delta a e f c s m (g c) d]
    unfold g;rw [add_sub_cancel_left,div_mul_cancel₀ _ hn.ne'];ring
  refine Or.inr ⟨g c,h₀,hg,ht,two_lt_card.mpr ⟨a,ha',b,hb',c,hc'',H.ne,h₁.symm,h₂.symm⟩,
    ha',hb',H.ne,by rw [inner_neg_left,real_inner_comm,H.af,neg_zero],
    by rw [inner_neg_left,H.orth,neg_zero],?_⟩
  intro u hu hu₁ hu₂
  rw [inner_neg_left,neg_lt_zero]
  obtain ⟨hu,he'⟩ := mem_face.mp hu
  have hs := (h _ hu).lt_of_ne (fun e => by
    have hh := mem_face.mpr ⟨hu,e⟩
    simp [he,hu₁,hu₂] at hh)
  rw [delta a e f u s m (g c) d] at he'
  exact pos_of_mul_pos_right (pos_of_mul_pos_right (by linarith : 0 < (g c-d)*(s/m*⟪f,u⟫))
    (sub_nonneg.mpr h₀.le)) (div_pos H.sp H.mp).le

end Axes
end Liu.Link.Bend

/-! ## TurnFan — Half-sectors in the vertex normal plane and uniqueness of direction -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob

open LensArea LensArea.Frame

def wedgeIn (V : Finset Space) (z : Space) (p : Dart) (u : Space) :=
  ∃ w, Out V z p.1 p.2 w ∧ ∃ i j h : ℝ, 0 < i ∧ 0 < j ∧ u = i • p.1 + j • w + h • z

theorem advantage (hv : Unit V) (o : Out V z a b w) (hi : 0 < k) (hj : 0 < l)
    (hu : u = k • a + l • w + h • z) (hc : c ∈ face V z) (hn : a ≠ c) :
    0 < k*(1-⟪a,c⟫) ∧ k*(1-⟪a,c⟫) ≤ ⟪u,a⟫-⟪u,c⟫ ∧
      (k*(1-⟪a,c⟫) = ⟪u,a⟫-⟪u,c⟫ ↔ b = c) := by
  have ha := hv _ (mem_face.mp o.left).1
  have hp := sub_pos.mpr (gap ha (hv _ (mem_face.mp hc).1) hn)
  refine ⟨mul_pos hi hp,?_⟩
  rw [hu]
  simp only [inner_add_left,real_inner_smul_left,o.fst,real_inner_self_eq_norm_sq,ha,
    (mem_face.mp o.left).2,(mem_face.mp hc).2]
  by_cases he : b = c
  · subst c;rw [o.snd];constructor
    · linarith
    simp;ring
  have h' := mul_neg_of_pos_of_neg hj (o.strict _ hc hn.symm (Ne.symm he))
  exact ⟨by linarith,iff_of_false (by linarith) he⟩

theorem wedge_unique (hv : Unit V) {p q : Dart} (hp : wedgeIn V z p u)
    (hq : wedgeIn V z q u) : p = q := by
  rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
  obtain ⟨w,o,i,j,h,hi,hj,hu⟩ := hp
  obtain ⟨v,g,m,n,r,hm,hn,hv'⟩ := hq
  have ha : a = c := by
    by_contra he
    obtain ⟨h₁,h₂,_⟩ := advantage hv o hi hj hu g.left he
    obtain ⟨h₃,h₄,_⟩ := advantage hv g hm hn hv' o.left (Ne.symm he)
    exact (sub_pos.mp (h₁.trans_le h₂)).asymm (sub_pos.mp (h₃.trans_le h₄))
  subst c
  have aux : ∀ {b d w v : Space} {i j h m n r : ℝ}, Out V z a b w → 0 < i → 0 < j →
      u = i • a + j • w + h • z → Out V z a d v → 0 < m → 0 < n →
      u = m • a + n • v + r • z → b ≠ d → i < m := by
    intro b d w v i j h m n r o hi hj hu g hm hn hv' hne
    obtain ⟨h₁,h₂,h₃⟩ := advantage hv o hi hj hu g.right g.ne
    have h₄ := (advantage hv g hm hn hv' g.right g.ne).2.2.mpr rfl
    exact lt_of_mul_lt_mul_right ((h₂.lt_of_ne (mt h₃.mp hne)).trans_eq h₄.symm)
      (pos_of_mul_pos_right h₁ hi.le).le
  have hb : b = d := by
    by_contra he
    exact (aux o hi hj hu g hm hn hv' he).asymm (aux g hm hn hv' o hi hj hu (Ne.symm he))
  rw [hb]

def hemi (z : Space) := unit ∩ {u : Space | 0 ≤ ⟪u,direction z⟫}
def Fan (V : Finset Space) (t : ℝ) (p : Dart) (z : Space) (S : Set Space) :=
  MeasurableSet S ∧ S ⊆ hemi z ∧ (∀ᵐ u ∂angular, u ∈ S → wedgeIn V z p u) ∧
    (z ∈ vertex V t ∨ S = ∅)

variable {p q : Dart} {S U : Set Space}
theorem fan_empty (V : Finset Space) (t : ℝ) (p : Dart) (z : Space) :
    Fan V t p z ∅ := ⟨MeasurableSet.empty,Set.empty_subset _,by simp,Or.inr rfl⟩

theorem Fan.disjoint (hv : Unit V) (hp : Fan V t p z S) (hq : Fan V t q z U) (hn : p ≠ q) :
    AEDisjoint angular S U := by
  change angular (S ∩ U) = 0
  have h : ∀ᵐ u ∂angular, u ∉ S ∩ U := by
    filter_upwards [hp.2.2.1,hq.2.2.1] with u hu hu' h
    exact hn (wedge_unique hv (hu h.1) (hu' h.2))
  rw [ae_iff] at h;simpa using h

def fee (S : Set Space) := 4*π*angular.real S

theorem fan_sum (hv : Unit V) (hz : z ∈ nodes V) (D : Finset Dart) (P : Dart → Set Space)
    (hp : ∀ p ∈ D, Fan V t p z (P p)) : ∑ p ∈ D, fee (P p) ≤ 2*π := by
  obtain ⟨x,hx,_,_⟩ := third hz 0 0
  have he := (mem_face.mp hx).2
  have hn : z ≠ 0 := by rintro rfl;simp at he
  have hm : angular.real (hemi z) = (1-(0:ℝ))/2 :=
    cap_measure (unit_norm (unit_mem hn)) le_rfl zero_le_one
  have hh : (⋃ p ∈ D, P p) ⊆ hemi z :=
    Set.iUnion₂_subset fun p h => (hp p h).2.1
  have hl := (measureReal_mono hh (measure_ne_top angular _)).trans_eq hm
  rw [measureReal_biUnion_finset₀ (fun i hi j hj hn => Fan.disjoint hv (hp _ hi) (hp _ hj) hn)
    (fun _ h => (hp _ h).1.nullMeasurableSet)] at hl
  unfold fee;rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hl pi_pos.le]

end Liu.Link.Bend

/-! ## TurnAngle — Angular deficit at a fixed endpoint as half-sector area -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob

open LensArea LensArea.Frame

namespace Axes
variable (H : Axes a b n e f s m)
include H


theorem n_axis : ⟪a,n⟫ = s := by
  rw [H.cut_coord,real_inner_self_eq_norm_sq,H.axis,H.ae];ring

theorem across (k : ℝ) : ⟪point a e f s m k,n⟫ = 0 := by
  rw [H.cut_coord,H.left,H.eastward,mul_div_cancel₀ _ H.mp.ne'];ring

theorem horizontal (k : ℝ) : ⟪point a e f s m k,side e f (arctan k)⟫ = 0 := by
  rw [side,inner_add_right,real_inner_smul_right,real_inner_smul_right,H.eastward,
    H.northward,cos_arctan,sin_arctan];ring

theorem wedge (hz : z = point a e f s m k) (ho : Out V z a b (-f))
    (hu : 0 < ⟪u,n⟫) (hd : ⟪u,side e f (arctan k)⟫ < 0) : wedgeIn V z (a,b) u := by
  subst z
  let z := point a e f s m k
  let i := ⟪u,n⟫/s
  let h := ⟪u,a⟫-i
  let x := u-(i • a+h • z)
  have hl : ⟪x,a⟫ = 0 := by
    unfold x z;rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,H.axis,H.left]
    unfold h;ring
  have hn : ⟪x,n⟫ = 0 := by
    unfold x z;rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      H.n_axis,H.across];unfold i;rw [div_mul_cancel₀ _ H.sp.ne'];ring
  have hr : ⟪x,b⟫ = 0 := by
    have hh := H.normal x
    rw [hn,hl,mul_zero] at hh;linarith
  obtain ⟨j,hj⟩ := on_line (H.left k) (H.right k) H.ne
    (show -f ≠ 0 by intro h;have h' := H.north;simp [neg_eq_zero.mp h] at h') ho.fst ho.snd hl hr
  have he : u = i • a + j • (-f) + h • z := by rw [hj];unfold x;abel
  refine ⟨-f,ho,i,j,h,div_pos hu H.sp,?_,he⟩
  have hf : ⟪-f,side e f (arctan k)⟫ = -cos (arctan k) := by
    rw [inner_neg_left,side,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm e f,H.ef,real_inner_self_eq_norm_sq,H.north];ring
  rw [he,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,H.side_axis,hf,show ⟪z,side e f (arctan k)⟫ = 0 from H.horizontal k] at hd
  exact pos_of_mul_pos_left (by linarith : 0 < j*cos (arctan k)) (cos_arctan_pos _).le

theorem angle (hz : z = point a e f s m k) (hv : z ∈ vertex V t) (ho : Out V z a b (-f)) :
    ∃ S, Fan V t (a,b) z S ∧ fee S = arccos (m*sin (arctan k)) := by
  have hne : z ≠ 0 := by
    intro h;have hh := (mem_face.mp ho.left).2;rw [h,inner_zero_left] at hh;norm_num at hh
  have ha : ‖direction z‖ = 1 := unit_norm (unit_mem hne)
  have hb : ‖-n‖ = 1 := by rw [norm_neg,H.unit_n]
  have h₁ : ⟪direction z,-n⟫ = 0 := by
    rw [direction,hz,real_inner_smul_left,inner_neg_right,H.across];ring
  have h₂ : ⟪side e f (arctan k),direction z⟫ = 0 := by
    rw [real_inner_comm,direction,hz,real_inner_smul_left,H.horizontal,mul_zero]
  refine ⟨sector (direction z) (-n) (side e f (arctan k)) 0,
    ⟨sector_meas ..,fun _ h => ⟨h.1,h.2.2.2⟩,?_,Or.inl hv⟩,?_⟩
  · filter_upwards [Polar.nontie hb,Polar.nontie (H.side_unit (arctan k))] with u hn hd h
    have h' := h.2.1.lt_of_ne hn
    rw [inner_neg_right,neg_lt_zero] at h'
    exact H.wedge hz ho h' (h.2.2.1.lt_of_ne hd)
  rw [fee,triangle_area ha hb (H.side_unit _),h₁,h₂,neg_zero,arccos_zero,inner_neg_left,
    H.side_cut,arccos_neg]
  ring

end Axes
end Liu.Link.Bend

/-! ## TurnTrack — Away from vertex radii, endpoints are locally fixed or follow an explicit formula -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob

open LensArea LensArea.Frame

def Regular (V : Finset Space) (r : ℝ) := ∀ z ∈ nodes V, cos r*‖z‖ ≠ 1

theorem reach_cont (hs : 0 < s) (ht : 0 < cos r) (m : ℝ) :
    ContinuousAt (fun u => reach s m (cos u)) r := by
  unfold reach
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos hs ht).ne'

namespace Axes
variable (H : Axes a b n e f s m)
include H

theorem track (ht : 0 < cos r) (hr : 0 < sin r) (hg : Regular V r)
    (h : Good V (point a e f s m d)) (he : face V (point a e f s m d) = {a,b})
    (hd : cos r*‖point a e f s m d‖ < 1) :
    ∃ K : ℝ → ℝ, ∃ S : Set Space,
      (∀ᶠ u in 𝓝 r, d < K u ∧ Stop V a e f s m (cos u) (K u)) ∧
      Fan V (cos r) (a,b) (point a e f s m (K r)) S ∧
      Jet r (fun u => charge m (cos u) (K u)) (π/2-fee S) := by
  obtain ⟨hm,h₁⟩ := H.inside ht hd
  have hc := reach_cont H.sp ht m
  have hl : ∀ᶠ u in 𝓝 r, d < reach s m (cos u) :=
    hc.eventually (Ioi_mem_nhds ((le_abs_self d).trans_lt h₁))
  have aux : (∀ᶠ u in 𝓝 r, Good V (point a e f s m (reach s m (cos u)))) →
      ∃ K : ℝ → ℝ, ∃ S : Set Space,
      (∀ᶠ u in 𝓝 r, d < K u ∧ Stop V a e f s m (cos u) (K u)) ∧
      Fan V (cos r) (a,b) (point a e f s m (K r)) S ∧
      Jet r (fun u => charge m (cos u) (K u)) (π/2-fee S) := by
    intro hu
    refine ⟨fun u => reach s m (cos u),∅,?_,fan_empty ..,?_⟩
    · filter_upwards [hl,hu] with u h₁ h₂
      exact ⟨h₁,h₂,le_rfl,fun _ _ h => h⟩
    simpa [fee] using moving H.sp H.eqn ht hm hr
  rcases H.barrier h he with hh|⟨k,hk,hg',hmax,hz,ho⟩
  · exact aux (hl.mono fun u hu => hh _ hu.le)
  rcases le_or_gt k (reach s m (cos r)) with hu|hu
  · have he : |k| ≤ reach s m (cos r) := abs_le.mpr ⟨by linarith [(abs_lt.mp h₁).1],hu⟩
    have hlt := ((H.within ht hm.le k).mpr he).lt_of_ne (hg _ hz)
    have h' := (le_abs_self k).trans_lt (H.inside ht hlt).2
    obtain ⟨S,hS,hfee⟩ := H.angle rfl ⟨hz,hg',hlt⟩ ho
    refine ⟨fun _ => k,S,?_,hS,?_⟩
    · filter_upwards [hc.eventually (Ioi_mem_nhds h')] with u hu'
      exact ⟨hk,hg',le_of_lt hu',fun i hi _ => hmax i hi⟩
    rw [hfee];exact fixed m k r
  apply aux
  filter_upwards [hl,hc.eventually (Iio_mem_nhds hu)] with u hu₁ hu₂
  exact between h hg' hu₁.le (le_of_lt hu₂)

end Axes
end Liu.Link.Bend

/-! ## TurnCharge — Second-order contribution and half-sector deduction of one oriented edge -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob


variable {p : Dart} {S U : Set Space}

theorem fan_fee (hv : Unit V) (hp : Fan V t p z S) :
    ∑ i ∈ vertices V t hv, (if i = z then fee S else 0) = fee S := by
  rw [sum_ite_eq']
  rcases hp.2.2.2 with hz|rfl
  · exact ite_eq_left ((mem_vertices hv).mpr hz)
  simp [fee]

theorem combine (hv : Unit V) (hp : Fan V t p z S) (hq : Fan V t p x U) (hn : z ≠ x) :
    ∃ P : Space → Set Space, (∀ i, Fan V t p i (P i)) ∧
      ∑ i ∈ vertices V t hv, fee (P i) = fee S + fee U := by
  let P := fun i => if i = z then S else if i = x then U else ∅
  refine ⟨P,?_,?_⟩
  · intro i
    unfold P;split
    · subst i;exact hp
    split
    · subst i;exact hq
    exact fan_empty ..
  calc
    _ = ∑ i ∈ vertices V t hv,
        ((if i = z then fee S else 0) + (if i = x then fee U else 0)) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i = z
      · simp [P,h,hn]
      by_cases he : i = x <;> simp [P,h,he,Ne.symm hn,fee]
    _ = _ := by rw [sum_add_distrib,fan_fee hv hp,fan_fee hv hq]

theorem edge_jet (hv : Unit V) (ht : 0 < cos r) (hr : 0 < sin r) (hg : Regular V r)
    (hp : p ∈ edges V (cos r)) :
    ∃ P : Space → Set Space, (∀ z, Fan V (cos r) p z (P z)) ∧
      Jet r (cost V p) (π - ∑ z ∈ vertices V (cos r) hv, fee (P z)) := by
  rcases p with ⟨a,b⟩
  obtain ⟨hn,z,hz,h₀,he⟩ := mem_edges.mp hp
  change face V z = {a,b} at he
  obtain ⟨ha,h₁⟩ := mem_face.mp (show a ∈ face V z by rw [he];simp)
  obtain ⟨hb,h₂⟩ := mem_face.mp (show b ∈ face V z by rw [he];simp)
  obtain ⟨n,e,f,s,m,H⟩ := axes (hv a ha) (hv b hb) hn h₁ h₂
  obtain ⟨d,rfl⟩ := H.realize h₁ h₂
  have hm := (H.inside ht h₀).1
  obtain ⟨K,S,hK,hS,hfirst⟩ := H.track ht hr hg hz he h₀
  obtain ⟨L,U,hL,hU,hsecond⟩ := H.rev.track ht hr hg (d := -d)
    (by rwa [point_neg,neg_neg]) (by rwa [point_neg,neg_neg]) (by rwa [point_neg,neg_neg])
  have hne : point a e f s m (K r) ≠ point a e (-f) s m (L r) := by
    intro h
    rw [point_neg] at h
    have hh := H.northward (K r)
    rw [h,H.northward] at hh
    have h' := mul_left_cancel₀ (div_pos H.sp H.mp).ne' hh
    linarith [hK.self_of_nhds.1,hL.self_of_nhds.1]
  obtain ⟨P,hP,hfee⟩ := combine hv hS hU hne
  refine ⟨P,hP,?_⟩
  rw [hfee,show π - (fee S + fee U) = π/2-fee S+(π/2-fee U) by ring]
  apply (hfirst.add hsecond).eq
  filter_upwards [hK,hL,(isOpen_lt continuous_const continuous_cos).eventually_mem ht,
    (isOpen_lt continuous_cos continuous_const).eventually_mem hm] with u hu hu' hut hum
  exact H.window_cost hv ha hut hum (stops hu.2 hu'.2 (by linarith [hu.1,hu'.1]))

end Liu.Link.Bend

/-! ## TurnRegular — Local constancy of active edges and full coverage outside a finite exceptional set -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob


def rangeR := Set.Ioo (0:ℝ) (π/2)
def start (P : ℝ → Prop) := sInf {r | r ∈ rangeR ∧ P r}

theorem stable {P : ℝ → Prop} (h : ∀ x ∈ rangeR, ∀ y ∈ rangeR, x ≤ y → P x → P y)
    (hr : r ∈ rangeR) (he : r ≠ start P) : ∀ᶠ u in 𝓝 r, P u ↔ P r := by
  let S := {u | u ∈ rangeR ∧ P u}
  have hn : ∀ᶠ u in 𝓝 r, u ∈ rangeR := isOpen_Ioo.eventually_mem hr
  rcases lt_or_gt_of_ne he with hl|hl
  · have hh : ∀ u ∈ rangeR, u < start P → ¬ P u := by
      intro u hu h' h''
      exact h'.not_ge (csInf_le (s := S) ⟨0,fun _ ht => ht.1.1.le⟩ ⟨hu,h''⟩)
    filter_upwards [hn,Iio_mem_nhds hl] with u hu hu'
    exact iff_of_false (hh _ hu hu') (hh _ hr hl)
  by_cases hS : S.Nonempty
  · obtain ⟨x,⟨hx,hp⟩,hxr⟩ := exists_lt_of_csInf_lt hS hl
    filter_upwards [hn,Ioi_mem_nhds hxr] with u hu hu'
    exact iff_of_true (h _ hx _ hu (le_of_lt hu') hp) (h _ hx _ hr hxr.le hp)
  filter_upwards [hn] with u hu
  exact iff_of_false (fun h => hS ⟨u,hu,h⟩) (fun h => hS ⟨r,hr,h⟩)

theorem finite_exc (hv : Unit V) :
    ∃ E : Finset ℝ, ∀ r ∈ rangeR, r ∉ E → Regular V r ∧
      (∀ᶠ u in 𝓝 r, edges V (cos u) = edges V (cos r)) ∧
      (caps V r = unit → ∀ᶠ u in 𝓝 r, caps V u = unit) := by
  let P := fun (p : Dart) u => Side V (cos u) p.1 p.2
  let Q := fun u => caps V u = unit
  let J := (nodes_finite hv).toFinset.image (fun z => arccos ‖z‖⁻¹)
  let D := (V ×ˢ V).image (fun p => start (P p))
  refine ⟨insert (start Q) (J ∪ D),?_⟩
  intro r hr he
  rw [mem_insert,mem_union,not_or,not_or] at he
  have mono : ∀ x ∈ rangeR, ∀ y ∈ rangeR, x ≤ y → cos y ≤ cos x :=
    fun x hx y hy => cos_le_cos_of_nonneg_of_le_pi hx.1.le (by linarith [hy.2,pi_pos])
  refine ⟨?_,?_,?_⟩
  · intro z hz h
    apply he.2.1
    refine mem_image.mpr ⟨z,((nodes_finite hv).mem_toFinset).mpr hz,?_⟩
    have hn : ‖z‖ ≠ 0 := fun hh => by simp [hh] at h
    have hh : cos r = ‖z‖⁻¹ := by rw [← one_div,eq_div_iff hn];exact h
    rw [← hh,arccos_cos hr.1.le (by linarith [hr.2,pi_pos])]
  · have hh : ∀ᶠ u in 𝓝 r, ∀ p ∈ V ×ˢ V, P p u ↔ P p r := by
      apply (eventually_all_finset _).mpr
      intro p hp
      refine stable ?_ hr (fun h => he.2.2 (mem_image.mpr ⟨p,hp,h.symm⟩))
      rintro x hx y hy hxy ⟨hn,z,hz,ht,hf⟩
      exact ⟨hn,z,hz,(mul_le_mul_of_nonneg_right (mono x hx y hy hxy) (norm_nonneg _)).trans_lt ht,hf⟩
    exact hh.mono fun u hu => filter_congr fun p hp => hu p hp
  intro hq
  have hh : ∀ᶠ u in 𝓝 r, Q u ↔ Q r := by
    refine stable ?_ hr he.1
    intro x hx y hy hxy h
    change caps V y = unit
    refine Set.Subset.antisymm (fun _ h => h.1) ?_
    intro v hv
    obtain ⟨h₁,a,ha,h₂⟩ := (show v ∈ caps V x by rw [show caps V x = unit from h];exact hv)
    exact ⟨h₁,a,ha,(mono x hx y hy hxy).trans h₂⟩
  exact hh.mono fun _ h => h.mpr hq

end Liu.Link.Bend

/-! ## TurnBending — Second-order perimeter bound for cap unions without extra geometric hypotheses -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob


open Layers
theorem sum_jet (hv : Unit V) (ht : 0 < cos r) (hr : 0 < sin r) (hg : Regular V r) :
    ∃ A, Jet r (fun u => ∑ p ∈ edges V (cos r), cost V p u) A ∧
      π*(edges V (cos r)).card - 2*π*(vertices V (cos r) hv).card ≤ A := by
  let D := edges V (cos r)
  let T := vertices V (cos r) hv
  have h := fun p (hp : p ∈ D) => edge_jet hv ht hr hg hp
  choose! P hP hJ using h
  refine ⟨_,Jet.sum D (cost V) (fun p => π-∑ z ∈ T, fee (P p z)) hJ,?_⟩
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm (D.card:ℝ),sum_comm]
  refine sub_le_sub_left ?_ _
  calc
    _ ≤ ∑ _z ∈ T, 2*π := sum_le_sum fun z hz =>
      fan_sum hv ((mem_vertices hv).mp hz).1 D (fun p => P p z) (fun p hp => hP p hp z)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem partial_bound (hv : Unit V) (ht : 0 < cos r) (ht' : cos r < 1) (hr : 0 < sin r)
    (hg : Regular V r) (he : ∀ᶠ u in 𝓝 r, edges V (cos u) = edges V (cos r))
    (hs : cos r < cos s) (hn : caps V r ≠ unit) :
    ∃ d, HasDerivAt (perimeter V) d r ∧ d ≤ 2*π*(pieces V s).card - capArea V r := by
  obtain ⟨A,hj,hA⟩ := sum_jet hv ht hr hg
  have hu : capArea V =ᶠ[𝓝 r] fun u =>
      2*π*V.card*(1-cos u) - ∑ p ∈ edges V (cos r), cost V p u := by
    filter_upwards [he,(isOpen_lt continuous_const continuous_cos).eventually_mem ht,
      (isOpen_lt continuous_cos continuous_const).eventually_mem ht'] with u hu h₁ h₂
    rw [area hv h₁ h₂,hu]
  obtain ⟨d,hd,h⟩ := hj.sub_from hu
  have hh : 2*(V.card:ℝ) + 2*((vertices V (cos r) hv).card:ℝ) ≤
      ((edges V (cos r)).card:ℝ) + 2*((pieces V s).card:ℝ) := by
    exact_mod_cast incomplete hv ht hs hn
  exact ⟨d,hd,by linarith only [hA,h,mul_le_mul_of_nonneg_left hh pi_pos.le]⟩

theorem covered (h : ∀ᶠ u in 𝓝 r, caps V u = unit) (hn : 2 ≤ (pieces V s).card) :
    ∃ d, HasDerivAt (perimeter V) d r ∧ d ≤ 2*π*(pieces V s).card - capArea V r := by
  have he : capArea V =ᶠ[𝓝 r] fun _ => 4*π*angular.real unit :=
    h.mono fun u hu => by rw [capArea,hu]
  have hd : perimeter V =ᶠ[𝓝 r] fun _ => (0:ℝ) :=
    he.deriv.trans (Eventually.of_forall fun _ => (hasDerivAt_const ..).deriv)
  refine ⟨0,(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq hd,?_⟩
  have hh : (2:ℝ) ≤ (pieces V s).card := by exact_mod_cast hn
  rw [he.eq_of_nhds]
  linarith [mul_le_mul_of_nonneg_left hh pi_pos.le,
    mul_le_mul_of_nonneg_left (measureReal_le_one (μ := angular) (s := unit)) pi_pos.le]

theorem bending : Liu.Link.Bending := by
  intro V hv s hs
  obtain ⟨E,hE⟩ := finite_exc hv
  refine ⟨E,?_⟩
  intro r hr he h
  have h₀ := hs.1.trans hr.1
  obtain ⟨hg,h₁,h₂⟩ := hE r ⟨h₀,hr.2⟩ he
  by_cases hn : caps V r = unit
  · exact covered (h₂ hn) (h.resolve_left (not_not.mpr hn))
  have hp : r < π := by linarith [hr.2,pi_pos]
  have ht := cos_pos_of_mem_Ioo (show r ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],hr.2⟩)
  exact partial_bound hv ht (by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hp.le h₀)
    (sin_pos_of_pos_of_lt_pi h₀ hp) hg h₁ (cos_lt_cos_of_nonneg_of_le_pi hs.1.le hp.le hr.1) hn

end Liu.Link.Bend
