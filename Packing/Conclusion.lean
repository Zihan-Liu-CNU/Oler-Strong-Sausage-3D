module

public import Packing.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Packing.Certificate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! ## Constants — Section 2 constants from trigonometry and bounds on π -/
namespace Liu.B
open Real
set_option autoImplicit false
noncomputable section

def omega0 : ℝ := 3*arccos (1/3)-π
def b : ℝ := (6*omega0-π)/(3*(4*π-20*omega0))
def rho : ℝ := √2
def R : ℝ := √2/2
def rStar : ℝ := 1/√(π*rho)

set_option maxHeartbeats 1000000 in
theorem acos_bounds :
    1.23095940 < arccos (1/3) ∧ arccos (1/3) < 1.23095943 := by
  have l : (1 : ℝ)/3 < cos 1.23095940 := by
    refine lt_trans ?_ (sum_lt_cos (by norm_num) (n := 8) (by exact ⟨4,rfl⟩) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have u : cos 1.23095943 < (1 : ℝ)/3 := by
    refine lt_trans (cos_lt_sum (by norm_num) (n := 9) (by exact ⟨4,rfl⟩) (by decide)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  constructor
  · have h := arccos_lt_arccos (by norm_num) l (cos_le_one _)
    rwa [arccos_cos (by norm_num) (by linarith [pi_gt_three])] at h
  · have h := arccos_lt_arccos (neg_one_le_cos _) u (by norm_num)
    rwa [arccos_cos (by norm_num) (by linarith [pi_gt_three])] at h

theorem b_bounds : 0.03594 < b ∧ b < 0.035942 := by
  have ⟨h₁,h₂⟩ := acos_bounds
  have p := pi_gt_d20
  have q := pi_lt_d20
  unfold b omega0
  have hd : 0 < 3*(4*π-20*(3*arccos (1/3)-π)) := by linarith
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> linarith

theorem rho_pos : 0 < rho := by unfold rho; positivity

theorem rho_bounds : 1.41421356 < rho ∧ rho < 1.41421357 := by
  unfold rho
  rw [lt_sqrt (by norm_num), sqrt_lt (by norm_num) (by norm_num)]
  norm_num

theorem rStar_bounds : 0.4744249 < rStar ∧ rStar < 0.474425 := by
  have ⟨l,u⟩ := rho_bounds
  have hp : 0 < π*rho := mul_pos pi_pos rho_pos
  have slo : 3.14159265358979323846 * 1.41421356 < π*rho :=
    by gcongr
       exact pi_gt_d20
  have shi : π*rho < 3.14159265358979323847 * 1.41421357 :=
    by have := rho_pos
       gcongr
       exact pi_lt_d20
  unfold rStar
  rw [lt_div_iff₀ (sqrt_pos.2 hp), div_lt_iff₀ (sqrt_pos.2 hp)]
  constructor
  · have h : √(π*rho) < 1/0.4744249 := (sqrt_lt hp.le (by norm_num)).2 (by linarith)
    linarith
  · have h : 1/0.474425 < √(π*rho) := (lt_sqrt (by norm_num)).2 (by linarith)
    linarith

theorem critical_scale : rho*π*rStar^2 = 1 := by
  unfold rStar
  rw [div_pow, sq_sqrt (mul_pos pi_pos rho_pos).le]
  have := rho_pos
  have := pi_pos
  field_simp

end
end Liu.B

/-!
## Global — Real inequality (12.7) from finite rational certificates

Bisection proposes endpoints. Each row checks their cubes. Monotonicity transfers the bounds to any
real roots satisfying the equations. The argument covers every pair with 13 ≤ n < 250 and 1 ≤ j ≤ n
independently of the trigonometric intervals.
-/
namespace Liu.B
set_option autoImplicit false

def pQ (n : ℕ) : ℚ :=
  if n ≤ 12 then 0 else if n ≤ 16 then 0.003 else if n = 17 then 0.006 else 0.008

def bonusQ (n j : ℕ) : ℚ :=
  if 2 ≤ j then (j : ℚ) / 2 * max 0 (17.5 - (n : ℚ)) else 0

noncomputable def p (n : ℕ) : ℝ := pQ n
noncomputable def bonus (n j : ℕ) : ℝ := bonusQ n j

theorem p_formula (n : ℕ) :
    p n = if n ≤ 12 then 0 else if n ≤ 16 then 0.003 else if n = 17 then 0.006 else 0.008 := by
  unfold p pQ
  split_ifs <;> simp [Rat.cast_ofScientific]

theorem bonus_formula (n j : ℕ) :
    bonus n j = if 2 ≤ j then (j : ℝ)/2 * max 0 (17.5-(n : ℝ)) else 0 := by
  unfold bonus bonusQ
  split_ifs <;> simp [Rat.cast_max, Rat.cast_ofScientific]

theorem bonus_nonneg (n j : ℕ) : 0 ≤ bonus n j := by
  rw [bonus_formula]
  split
  · exact mul_nonneg (by positivity) (le_max_left _ _)
  · exact le_rfl

/-- The function L in (12.3) with argument w in place of v. -/
noncomputable def diameterBound (n : ℕ) (w : ℝ) : ℝ :=
  (n : ℝ) - (w+0.045)^3 - 2.57*(w+0.045)^2 - 0.63

noncomputable def pay (n : ℕ) (w : ℝ) : ℝ :=
  min (p n) (0.062/diameterBound n w)

/-- Left side of (12.7), where w³ = j − 0.368 and s³ = j. -/
noncomputable def residual (n j : ℕ) (w s : ℝ) : ℝ :=
  ((n : ℝ)-j)*pay n w + 1.2*s^2*(p n-pay n w) - 0.369*j/(n : ℝ) + b*bonus n j

namespace Cert

def diam (n : ℕ) (a : ℚ) : ℚ := (n : ℚ)-(a+0.045)^3-2.57*(a+0.045)^2-0.63

def test (n j : ℕ) (a d y : ℚ) : Prop :=
  0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ y ∧
  a^3 ≤ (j : ℚ)-0.368 ∧ (j : ℚ)-0.368 ≤ d^3 ∧ y^3 ≤ (j : ℚ) ∧
  ((n : ℚ) < (a+0.904)^3 ∨
   (0 < diam n d ∧
     0.0012 < ((n : ℚ)-j)*min (pQ n) (0.062/diam n a) +
       1.2*y^2*(pQ n-min (pQ n) (0.062/diam n d)) -
       0.369*j/(n : ℚ) + 0.03594*bonusQ n j))

theorem scaled_p (n : ℕ) : pQ n = (P n : ℚ)/1000 := by
  unfold pQ P
  split_ifs <;> norm_num

theorem scaled_bonus (n j : ℕ) : bonusQ n j = (H n j : ℚ)/4 := by
  unfold bonusQ H
  split_ifs
  · rw [Nat.cast_mul]
    rcases le_total (2*n) 35 with h|h
    · rw [Nat.cast_sub h]
      push_cast
      have hn : (2:ℚ)*n ≤ 35 := by exact_mod_cast h
      rw [max_eq_right (by linarith : (0:ℚ) ≤ 17.5-n)]
      ring
    · rw [Nat.sub_eq_zero_of_le h]
      have hn : (35:ℚ) ≤ 2*n := by exact_mod_cast h
      rw [max_eq_left (by linarith : (17.5:ℚ)-n ≤ 0)]
      simp
  · simp

theorem scaled_diam {n a : ℕ} (h : 0 < L n a) :
    diam n ((a:ℚ)/U) = (L n a:ℚ)/U^3 := by
  unfold L at *
  rw [Nat.cast_sub (Nat.sub_pos_iff_lt.mp h).le]
  norm_num [diam,U]
  ring

theorem scaled_pay {n a : ℕ} (h : 0 < L n a) :
    min (pQ n) (0.062/diam n ((a:ℚ)/U)) = (M n a:ℚ)/(1000*L n a) := by
  have hl : (0:ℚ) < L n a := by exact_mod_cast h
  have hu : (0:ℚ) < U := by norm_num [U]
  rw [scaled_p,scaled_diam h,M,Nat.cast_min,← min_div_div_right (by positivity)]
  apply congrArg₂ min
  · rw [Nat.cast_mul]
    field_simp
  · rw [Nat.cast_mul,Nat.cast_pow]
    rw [show ((62:ℕ):ℚ) = 62 by norm_num,show (0.062:ℚ) = 62/1000 by norm_num]
    field_simp

set_option maxHeartbeats 1000000 in
theorem unscale {n j a d y : ℕ} (hn : 13 ≤ n) (hj : j ≤ n)
    (h : good n j a d y = true) :
    (n:ℚ) < ((a:ℚ)/U+0.904)^3 ∨
      (0 < diam n ((d:ℚ)/U) ∧
      0.0012 < ((n:ℚ)-j)*min (pQ n) (0.062/diam n ((a:ℚ)/U)) +
        1.2*((y:ℚ)/U)^2*(pQ n-min (pQ n) (0.062/diam n ((d:ℚ)/U))) -
        0.369*j/(n:ℚ) + 0.03594*bonusQ n j) := by
  simp only [good,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨⟨hd,ha⟩,h⟩
  · left
    have he : (n:ℚ)*U^3 < ((a:ℚ)+90400000)^3 := by exact_mod_cast h
    norm_num [U] at he ⊢
    linarith only [he]
  right
  have hn' : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha' : (0:ℚ) < L n a := by exact_mod_cast ha
  have hd' : (0:ℚ) < L n d := by exact_mod_cast hd
  have hu : (0:ℚ) < U := by norm_num [U]
  refine ⟨by rw [scaled_diam hd]; positivity,?_⟩
  have hmin : M n d ≤ P n*L n d := min_le_left _ _
  have hc := Nat.cast_lt (α := ℚ) |>.mpr h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hj,
    Nat.cast_sub hmin,Nat.cast_ofNat] at hc
  rw [scaled_pay ha,scaled_pay hd,scaled_p,scaled_bonus]
  field_simp
  linarith only [hc]

theorem exists_test {n j : ℕ} (hn : 13 ≤ n) (hn' : n < 250) (hj : 1 ≤ j) (hj' : j ≤ n) :
    ∃ a d y : ℚ, test n j a d y := by
  have jm : j ∈ List.range' 1 249 := List.mem_range'.2 ⟨j-1,by omega,by omega⟩
  have nm : n ∈ List.range' (max 13 j) (250-max 13 j) :=
    List.mem_range'.2 ⟨n - max 13 j,by omega,by omega⟩
  have h := List.all_eq_true.mp checked j jm
  simp only [line,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hd⟩,hy⟩,hr⟩ := h
  let a := cbr (1000*j-368)
  let y := cbr (1000*j)
  refine ⟨(a:ℚ)/U,((a+1:ℕ):ℚ)/U,(y:ℚ)/U,by positivity,by positivity,by positivity,
    ?_,?_,?_,unscale hn hj' (List.all_eq_true.mp hr n nm)⟩
  · have h₁ : (a:ℚ)^3 + 368000000000000000000000 ≤ (j:ℚ)*U^3 := by exact_mod_cast ha
    norm_num [U] at h₁ ⊢
    linarith
  · have h₂ : (j:ℚ)*U^3 ≤ ((a:ℚ)+1)^3 + 368000000000000000000000 := by exact_mod_cast hd
    norm_num [U] at h₂ ⊢
    linarith
  · have h₃ : (y:ℚ)^3 ≤ (j:ℚ)*U^3 := by exact_mod_cast hy
    norm_num [U] at h₃ ⊢
    linarith

theorem cast_diam (n : ℕ) (a : ℚ) : (diam n a : ℝ) = diameterBound n (a : ℝ) := by
  simp [diam,diameterBound,Rat.cast_ofScientific]

theorem sound {n j : ℕ} {a d y : ℚ} (h : test n j a d y) (hjn : j ≤ n)
    {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hw3 : w^3 = (j : ℝ)-0.368) (hs3 : s^3 = (j : ℝ))
    (hadm : (w+0.904)^3 ≤ (n : ℝ)) :
    0 < diameterBound n w ∧ 0.0012 < residual n j w s := by
  obtain ⟨ha,hd,hy,ha3,hd3,hy3,hr⟩ := h
  have a0 : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have d0 : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have y0 : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have al : (a : ℝ) ≤ w := by
    apply (pow_le_pow_iff_left₀ a0 hw (by decide : 3 ≠ 0)).mp
    rw [hw3]
    simpa [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr ha3
  have du : w ≤ (d : ℝ) := by
    apply (pow_le_pow_iff_left₀ hw d0 (by decide : 3 ≠ 0)).mp
    rw [hw3]
    simpa [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr hd3
  have yl : (y : ℝ) ≤ s := by
    apply (pow_le_pow_iff_left₀ y0 hs (by decide : 3 ≠ 0)).mp
    rw [hs3]
    simpa using (Rat.cast_le (K := ℝ)).mpr hy3
  rcases hr with he | ⟨hl,hres⟩
  · have ex : (n : ℝ) < ((a : ℝ)+0.904)^3 := by
      simpa [Rat.cast_ofScientific] using (Rat.cast_lt (K := ℝ)).mpr he
    exact ((not_lt_of_ge hadm) (ex.trans_le (by gcongr))).elim
  have dl : 0 < diameterBound n d := by
    simpa [cast_diam] using (Rat.cast_lt (K := ℝ)).mpr hl
  have dlow : diameterBound n d ≤ diameterBound n w := by
    unfold diameterBound
    gcongr
  have dhigh : diameterBound n w ≤ diameterBound n a := by
    unfold diameterBound
    gcongr
  have dw := dl.trans_le dlow
  have qlo : min (p n) (0.062/diameterBound n a) ≤ pay n w :=
    min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) dw dhigh)
  have qhi : pay n w ≤ min (p n) (0.062/diameterBound n d) :=
    min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) dl dlow)
  have hjr : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have h₁ := mul_le_mul_of_nonneg_left qlo (sub_nonneg.mpr hjr)
  have h₂ := mul_le_mul (show 1.2*(y : ℝ)^2 ≤ 1.2*s^2 by gcongr)
    (sub_le_sub_left qhi (p n)) (sub_nonneg.mpr (min_le_left _ _)) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right b_bounds.1.le (bonus_nonneg n j)
  refine ⟨dw, lt_of_lt_of_le ?_ (add_le_add (sub_le_sub (add_le_add h₁ h₂) (le_refl (0.369*j/(n : ℝ)))) h₃)⟩
  simpa only [Rat.cast_ofScientific, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_pow, Rat.cast_min, cast_diam, p, bonus] using
    (Rat.cast_lt (K := ℝ)).mpr hres

end Cert

/-- Inequality (12.7) for all pairs that survive (12.2), including the equality boundary. -/
theorem global_12_7 {n j : ℕ} (hn : 13 ≤ n) (hn' : n < 250) (hj : 1 ≤ j) (hj' : j ≤ n)
    {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hw3 : w^3 = (j : ℝ)-0.368) (hs3 : s^3 = (j : ℝ))
    (hadm : (w+0.904)^3 ≤ (n : ℝ)) :
    0 < diameterBound n w ∧ 0.0012 < residual n j w s := by
  obtain ⟨_,_,_,h⟩ := Cert.exists_test hn hn' hj hj'
  exact Cert.sound h hj' hw hs hw3 hs3 hadm

end Liu.B

/-!
## Threshold — Threshold equation and reduction to all radii in Section 7

The Steiner polynomial for W uses volume V, surface area S and first intrinsic volume M. This step
is independent of how the sites determine the coefficients.
-/
namespace Liu.B
open Real
set_option autoImplicit false
noncomputable section

def chain (n : ℕ) (r : ℝ) : ℝ := π*r^2*((n : ℝ)-1+4*r/3)
def W (V S M r : ℝ) : ℝ := V+r*S+π*r^2*M+4*π*r^3/3
def excess (r : ℝ) : ℝ := rho*π*r^2-1

def Threshold (n : ℕ) (r : ℝ) : Prop := 0 < r ∧ rho * chain n r = (n : ℝ)

theorem density_bounds : 4.4428 < rho*π ∧ rho*π < 4.443 := by
  have ⟨l,u⟩ := rho_bounds
  have l' : 1.41421356*3.141592 < rho*π := by gcongr; exact pi_gt_d6
  have u' : rho*π < 1.41421357*3.141593 := by gcongr; exact pi_lt_d6
  constructor <;> linarith

theorem chain_strict {n : ℕ} (hn : 1 ≤ n) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    rho*chain n r < rho*chain n s := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := hr.trans_lt hrs
  have := rho_pos
  have := pi_pos
  unfold chain
  have h : 0 < (n : ℝ)-1+4*s/3 := by linarith
  apply mul_lt_mul_of_pos_left _ rho_pos
  calc
    _ ≤ π*r^2*((n : ℝ)-1+4*s/3) := by gcongr
    _ < _ := mul_lt_mul_of_pos_right (by gcongr) h

/-- For every n ≥ 1 the equation has a unique positive root. -/
theorem threshold_unique {n : ℕ} (hn : 1 ≤ n) : ∃! r, Threshold n r := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : rho*chain n 0 < (n : ℝ) := by
    simp only [chain, mul_zero]
    linarith
  have h1 : (n : ℝ) ≤ rho*chain n 1 := by
    unfold chain
    nlinarith [mul_nonneg (sub_nonneg.mpr density_bounds.1.le) (Nat.cast_nonneg (α := ℝ) n),
      density_bounds.1]
  have hc : Continuous (fun r => rho*chain n r) := by
    unfold chain
    fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn
    (show (n : ℝ) ∈ Set.Icc (rho*chain n 0) (rho*chain n 1) from ⟨h0.le,h1⟩)
  change rho * chain n r = (n : ℝ) at he
  have hp : 0 < r := lt_of_le_of_ne hr.1 (by intro h; rw [← h] at he; exact h0.ne he)
  refine ⟨r,⟨hp,he⟩,?_⟩
  rintro u ⟨hu,heu⟩
  rcases lt_trichotomy u r with h|h|h
  · exact ((chain_strict hn hu.le h).ne (heu.trans he.symm)).elim
  · exact h
  · exact ((chain_strict hn hp.le h).ne (he.trans heu.symm)).elim

theorem threshold_above_star {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : Threshold n r) :
    rStar < r := by
  have h : rho*chain n rStar < (n : ℝ) := by
    unfold chain
    rw [← mul_assoc, ← mul_assoc, critical_scale]
    linarith [rStar_bounds.2]
  by_contra! hle
  rcases hle.eq_or_lt with he|hlt
  · exact h.ne (he ▸ hr.2)
  · exact (chain_strict hn hr.1.le hlt).not_ge (h.le.trans hr.2.ge)

theorem threshold_upper {n : ℕ} {r u : ℝ} (hn : 1 ≤ n) (hr : Threshold n r)
    (hu0 : 0 ≤ u) (htest : (n : ℝ) < rho*chain n u) : r < u := by
  by_contra! hu
  rcases hu.eq_or_lt with he|hlt
  · rw [he,hr.2] at htest
    exact htest.false
  · exact (chain_strict hn hu0 hlt).not_ge (hr.2.le.trans htest.le)

theorem radius_four {n : ℕ} (hn : 4 ≤ n) {r : ℝ} (hr : Threshold n r) : r < 0.496 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  apply threshold_upper (by omega) hr (by norm_num)
  unfold chain
  have h := mul_le_mul_of_nonneg_right density_bounds.1.le
    (show 0 ≤ (n : ℝ)-1+4*0.496/3 by linarith)
  linarith

theorem radius_thirteen {n : ℕ} (hn : 13 ≤ n) {r : ℝ} (hr : Threshold n r) : r < 0.482 := by
  have hn' : (13 : ℝ) ≤ n := by exact_mod_cast hn
  apply threshold_upper (by omega) hr (by norm_num)
  unfold chain
  have h := mul_le_mul_of_nonneg_right density_bounds.1.le
    (show 0 ≤ (n : ℝ)-1+4*0.482/3 by linarith)
  linarith

theorem excess_bounds {n : ℕ} (hn : 13 ≤ n) {r : ℝ} (hr : Threshold n r) :
    (n : ℝ)*excess r < 0.369 ∧ excess r < 0.029 := by
  have hr0 := hr.1
  have hr1 := radius_thirteen hn hr
  have hpoly : r^2*(1-4*r/3) ≤ 0.482^2*(1-4*0.482/3) := by
    have hA : 0 ≤ 0.482-r := by linarith
    have hB : r^2 ≤ 0.482*r := by nlinarith
    have hC : 0 ≤ (0.482+r) - 4/3*(0.482^2+0.482*r+r^2) := by linarith
    linarith [mul_nonneg hA hC]
  have hid : (n : ℝ)*excess r = rho*π*(r^2*(1-4*r/3)) := by
    have he := hr.2
    unfold chain at he
    unfold excess
    linarith
  have h : (n : ℝ)*excess r < 0.369 := by
    rw [hid]
    have h₁ := mul_le_mul_of_nonneg_left hpoly (mul_pos rho_pos pi_pos).le
    linarith [density_bounds.2]
  refine ⟨h,?_⟩
  have hn' : (13 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hc
  nlinarith

/-- The normalized Steiner difference decreases with radius. Cross multiplication avoids division by zero. -/
theorem small_radius {V S M a r : ℝ} {n : ℕ}
    (hV : 0 ≤ V) (hS : 0 ≤ S) (hr : 0 < r) (hra : r ≤ a)
    (h : chain n a ≤ W V S M a) : chain n r ≤ W V S M r := by
  have ha := hr.trans_le hra
  have hid : a^2*(W V S M r-chain n r) =
      r^2*(W V S M a-chain n a)+(a-r)*((a+r)*V+a*r*S) := by
    unfold W chain
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < a^2 by positivity)
  rw [hid]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h))
    (mul_nonneg (sub_nonneg.mpr hra) (by positivity))

theorem steiner_strict {V S M a r : ℝ}
    (hS : 0 ≤ S) (hM : 0 ≤ M) (ha : 0 < a) (har : a < r) :
    W V S M a < W V S M r := by
  have h₂ : π*a^2*M ≤ π*r^2*M := by gcongr
  have h₃ : 4*π*a^3/3 < 4*π*r^3/3 := by gcongr
  unfold W
  linarith [mul_le_mul_of_nonneg_right har.le hS]

/-- The consequence of Section 7 retains the strict inequality in the second branch. -/
theorem all_radii {V S M a : ℝ} {n : ℕ} (hV : 0 ≤ V) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (ha : Threshold n a) (h : (n : ℝ) ≤ rho*W V S M a) (r : ℝ) (hr : 0 < r) :
    chain n r ≤ W V S M r ∨ (n : ℝ)/√2 < W V S M r := by
  rcases le_or_gt r a with hle|hlt
  · exact Or.inl (small_radius hV hS hr hle
      ((mul_le_mul_iff_right₀ rho_pos).mp (ha.2.le.trans h)))
  · right
    apply (div_lt_iff₀ rho_pos).2
    rw [mul_comm]
    exact h.trans_lt (mul_lt_mul_of_pos_left (steiner_strict hS hM ha.1 hlt) rho_pos)

end
end Liu.B

/-!
## Balance — From geometric estimates to the sum in Section 12

LocalData records the geometric inputs as real numbers indexed by Fin n. Contact weights on the
diagonal are one.
-/
namespace Liu.B
open Real Finset
set_option autoImplicit false
noncomputable section

def cubeRoot (x : ℝ) : ℝ := x ^ ((3 : ℝ)⁻¹)
def w (j : ℕ) := cubeRoot ((j : ℝ) - 0.368)
def s (j : ℕ) := cubeRoot (j : ℝ)
def tau : ℝ := (2*π/3-(1+12*b))/(4*π*R^2)

theorem cubeRoot_spec {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ cubeRoot x ∧ cubeRoot x ^ 3 = x := by
  refine ⟨rpow_nonneg hx _, ?_⟩
  simpa [cubeRoot] using rpow_inv_natCast_pow hx (by decide : (3 : ℕ) ≠ 0)

theorem tau_lower : 0.1055 < tau := by
  have hR : R^2 = 1/2 := by
    unfold R
    rw [div_pow,sq_sqrt (by norm_num)]
    norm_num
  unfold tau
  rw [hR, lt_div_iff₀ (by positivity)]
  linarith [pi_gt_d6,b_bounds.2]

theorem target_bounds (n : ℕ) : 0 ≤ p n ∧ p n ≤ 0.008 := by
  rw [p_formula]
  split_ifs <;> norm_num

def deficit {n : ℕ} (f : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  13 - ∑ v, f i v

/-- Geometric hypotheses for the summation. The field vol gives W at the threshold radius and area gives the exposed spherical area. -/
structure LocalData (n : ℕ) (r vol : ℝ) where
  D : Finset (Fin n)
  Y : Finset (Fin n)
  Q : Fin n → ℝ
  area : Fin n → ℝ
  f : Fin n → Fin n → ℝ
  diag : ∀ i, f i i = 1
  weight_le : ∀ i v, f i v ≤ 1
  kissing : ∀ i, 0 ≤ deficit f i
  deep : ∀ i ∈ D, deficit f i < 1
  separate : Disjoint Y D
  area_nonneg : ∀ i ∈ D, 0 ≤ area i
  /-- Use a(n−δ) = n at the threshold in (7.2). -/
  balance : (∑ i, Q i) ≤ rho*vol-(n : ℝ)
  /-- Lemma 11.1 and equation (11.2). -/
  ordinary : ∀ i ∉ D, 0 ≤ Q i
  near : ∀ i ∈ Y, p n ≤ Q i
  inside : ∀ i ∈ D, b*deficit f i - excess r + tau*area i ≤ Q i
  /-- Weak form of (12.2) under strict failure of the target bound. -/
  admissible : D.Nonempty → rho*vol < (n : ℝ) → (w D.card+0.904)^3 ≤ (n : ℝ)
  /-- Combine (11.1) and (12.3) when L is positive. -/
  far : D.Nonempty → rho*vol < (n : ℝ) → 0 < diameterBound n (w D.card) →
    ∀ i ∉ D, pay n (w D.card) ≤ Q i
  /-- The two-layer surface area estimate of Section 12.2. -/
  surface : D.Nonempty →
    1.2*(s D.card)^2 ≤ (Y.card : ℝ)+(∑ i ∈ D, area i)/π
  /-- Equation (12.5) excluding the two endpoints. -/
  common : ∀ i ∈ D, ∀ k ∈ D, i ≠ k →
    (∑ v ∈ (univ.erase i).erase k, min (f i v) (f k v)) ≤ 6.5

namespace LocalData
variable {n : ℕ} {r vol : ℝ} (d : LocalData n r vol)

theorem card_bound : d.D.card ≤ n := by simpa using card_le_univ d.D

theorem deep_size (h : d.D.Nonempty) : 13 ≤ n := by
  obtain ⟨i,hi⟩ := h
  have hf := sum_le_card_nsmul univ (d.f i) 1 (fun v _ => d.weight_le i v)
  simp at hf
  have hd := d.deep i hi
  unfold deficit at hd
  have hn : (12 : ℝ) < n := by linarith
  exact_mod_cast hn

theorem pair_lower {i k : Fin n} (hi : i ∈ d.D) (hk : k ∈ d.D) (hne : i ≠ k) :
    max 0 (17.5-(n : ℝ)) ≤ deficit d.f i + deficit d.f k := by
  have hc := d.common i hi k hk hne
  rw [sum_erase_eq_sub (by simp [hne.symm]),sum_erase_eq_sub (mem_univ i)] at hc
  have hu := sum_le_card_nsmul univ (fun v => max (d.f i v) (d.f k v)) 1
    (fun v _ => max_le (d.weight_le i v) (d.weight_le k v))
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hu
  have he := sum_congr (rfl : (univ : Finset (Fin n)) = univ)
    (fun v _ => max_add_min (d.f i v) (d.f k v))
  rw [sum_add_distrib,sum_add_distrib] at he
  refine max_le (add_nonneg (d.kissing i) (d.kissing k)) ?_
  unfold deficit
  linarith [min_le_left (d.f i i) (d.f k i), min_le_right (d.f i k) (d.f k k),
    d.diag i, d.diag k]

/-- Sum over ordered pairs of distinct sites and divide by 2(j−1) to obtain (12.6). -/
theorem total_deficit : bonus n d.D.card ≤ ∑ i ∈ d.D, deficit d.f i := by
  rw [bonus_formula]
  split
  next hj =>
    let t := max 0 (17.5-(n : ℝ))
    let f := deficit d.f
    have row (i : Fin n) (hi : i ∈ d.D) :
        ((d.D.card : ℝ)-1)*t + 2*f i ≤ (d.D.card : ℝ)*f i + ∑ k ∈ d.D, f k := by
      have h : (∑ k ∈ d.D, (t + if i = k then 2*f i-t else 0)) ≤
          ∑ k ∈ d.D, (f i+f k) := by
        apply sum_le_sum
        intro k hk
        by_cases he : i = k
        · subst k
          simp only [ite_true]
          linarith
        · rw [ite_eq_right he,add_zero]
          exact d.pair_lower hi hk he
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hi] at h
      linarith
    have hsum := sum_le_sum row
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_sum, ← mul_sum] at hsum
    have hj' : (2 : ℝ) ≤ d.D.card := by exact_mod_cast hj
    change (d.D.card : ℝ)/2*t ≤ ∑ i ∈ d.D, f i
    apply (mul_le_mul_iff_right₀ (show 0 < 2*((d.D.card : ℝ)-1) by linarith)).mp
    linarith
  next => exact sum_nonneg fun i _ => d.kissing i

/-- Use the pointwise and two-layer estimates to derive (12.4), then apply (12.6). -/
theorem sum_bound (hd : d.D.Nonempty) {q : ℝ} (hq : 0 ≤ q) (hp : q ≤ p n)
    (ho : ∀ i ∉ d.D, q ≤ d.Q i) :
    ((n : ℝ)-d.D.card)*q + 1.2*(s d.D.card)^2*(p n-q)
      - excess r*d.D.card + b*bonus n d.D.card ≤ ∑ i, d.Q i := by
  have hdeep := sum_le_sum d.inside
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at hdeep
  have hout : (∑ i ∈ d.Dᶜ, (q + if i ∈ d.Y then p n-q else 0)) ≤
      ∑ i ∈ d.Dᶜ, d.Q i := by
    apply sum_le_sum
    intro i hi
    by_cases hy : i ∈ d.Y
    · rw [ite_eq_left hy]
      linarith [d.near i hy]
    · rw [ite_eq_right hy,add_zero]
      exact ho i (mem_compl.mp hi)
  have hf : d.Dᶜ.filter (· ∈ d.Y) = d.Y := by
    ext i
    simp only [mem_filter, mem_compl]
    exact ⟨And.right, fun hi => ⟨disjoint_left.mp d.separate hi, hi⟩⟩
  rw [sum_add_distrib, ← sum_filter, hf, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, card_compl, Fintype.card_fin, Nat.cast_sub d.card_bound] at hout
  have ht : (p n-q)/π ≤ tau := by
    rw [div_le_iff₀ pi_pos]
    have hh := mul_lt_mul_of_pos_right tau_lower pi_pos
    linarith [(target_bounds n).2,pi_gt_three]
  have harea := mul_le_mul_of_nonneg_left ht (sum_nonneg d.area_nonneg)
  rw [← mul_div_assoc, mul_comm _ tau] at harea
  have hsurf := mul_le_mul_of_nonneg_right (d.surface hd) (sub_nonneg.mpr hp)
  rw [add_mul,div_mul_eq_mul_div] at hsurf
  have hb := mul_le_mul_of_nonneg_left d.total_deficit (show 0 ≤ b by linarith [b_bounds.1])
  rw [← sum_add_sum_compl d.D d.Q]
  linarith

end LocalData
end
end Liu.B

/-!
## Conclusion — Scalar conclusion for Theorem B

Nonnegative Steiner coefficients and LocalData at the threshold imply (1.2). The proof treats
finite enumeration, n ≥ 250 and empty D.
-/
namespace Liu.B
open Real Finset
set_option autoImplicit false
noncomputable section

theorem cost_bound {n j : ℕ} {r : ℝ} (hn : 13 ≤ n) (hr : Threshold n r) :
    excess r * (j : ℝ) ≤ 0.369*j/(n : ℝ) := by
  have h : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ h]
  linarith [mul_le_mul_of_nonneg_right (excess_bounds hn hr).1.le (Nat.cast_nonneg (α := ℝ) j)]

/-- For n ≥ 250 the argument dispenses with both the finite table and the diameter bound. -/
theorem large_payment {n j : ℕ} (hn : 250 ≤ n) (hj : j ≤ n) :
    0.369*j/(n : ℝ) ≤ 1.2*(s j)^2*p n := by
  obtain ⟨hs,hcube⟩ := cubeRoot_spec (Nat.cast_nonneg (α := ℝ) j)
  change 0 ≤ s j at hs
  change s j ^ 3 = (j : ℝ) at hcube
  have hn' : (250 : ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hp : (0 : ℝ) < n := by linarith
  have hpow : (0.369 : ℝ)^3 < (1.2*0.008)^3*(n : ℝ)^2 := by
    have : (250 : ℝ)^2 ≤ (n : ℝ)^2 := by gcongr
    linarith
  have h : 0.369*s j < 1.2*0.008*(n : ℝ) := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow,hcube,mul_pow]
    have h₁ := mul_le_mul_of_nonneg_left hj' (show (0 : ℝ) ≤ 0.369^3 by norm_num)
    linarith [mul_lt_mul_of_pos_right hpow hp]
  have he : p n = 0.008 := by rw [p_formula]; split_ifs <;> first | rfl | omega
  rw [he,div_le_iff₀ hp,← hcube]
  linarith [mul_le_mul_of_nonneg_right h.le (sq_nonneg (s j))]

theorem at_threshold {n : ℕ} {r vol : ℝ} (hr : Threshold n r) (d : LocalData n r vol) :
    (n : ℝ) ≤ rho*vol := by
  by_contra! hbad
  have neg : (∑ i, d.Q i) < 0 := d.balance.trans_lt (by linarith)
  by_cases hd : d.D.Nonempty
  · have hj : 1 ≤ d.D.card := card_pos.mpr hd
    have hn := d.deep_size hd
    have hc := cost_bound (j := d.D.card) hn hr
    by_cases hsmall : n < 250
    · have hj' : (1 : ℝ) ≤ d.D.card := by exact_mod_cast hj
      have ⟨hw,hw3⟩ := cubeRoot_spec (show 0 ≤ (d.D.card : ℝ)-0.368 by linarith)
      have ⟨hs,hs3⟩ := cubeRoot_spec (Nat.cast_nonneg (α := ℝ) d.D.card)
      have ⟨hl,hres⟩ := global_12_7 hn hsmall hj d.card_bound hw hs hw3 hs3 (d.admissible hd hbad)
      change 0 < diameterBound n (w d.D.card) at hl
      change 0.0012 < residual n d.D.card (w d.D.card) (s d.D.card) at hres
      have hq : 0 ≤ pay n (w d.D.card) :=
        le_min (target_bounds n).1 (div_nonneg (by norm_num) hl.le)
      have hsum := d.sum_bound hd hq (min_le_left _ _) (d.far hd hbad hl)
      unfold residual at hres
      linarith
    · have hsum := d.sum_bound hd (le_refl 0) (target_bounds n).1 d.ordinary
      have hlarge := large_payment (le_of_not_gt hsmall) d.card_bound
      have hb := mul_nonneg (show 0 ≤ b by linarith [b_bounds.1]) (bonus_nonneg n d.D.card)
      linarith
  · have hn : 0 ≤ ∑ i, d.Q i :=
      sum_nonneg fun i _ => d.ordinary i (fun hi => hd ⟨i,hi⟩)
    exact neg.not_ge hn

/-- The scalar form of Theorem B assumes a construction of LocalData at the unique positive root. -/
theorem strong_sausage_of_local_data {n : ℕ} (hn : 1 ≤ n) {V S M : ℝ}
    (hV : 0 ≤ V) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (geo : ∀ a, Threshold n a → Nonempty (LocalData n a (W V S M a)))
    (r : ℝ) (hr : 0 < r) :
    π*r^2*((n : ℝ)-1+4*r/3) ≤ W V S M r ∨ (n : ℝ)/√2 < W V S M r := by
  obtain ⟨a,ha,_⟩ := threshold_unique hn
  obtain ⟨d⟩ := geo a ha
  exact all_radii hV hS hM ha (at_threshold ha d) r hr

/-- Steiner expansion of (1.3) with the surface coefficient written as ρ times rStar. -/
theorem critical_oler {n : ℕ} {V S M : ℝ}
    (h : (n : ℝ)-(1-4*rStar/3) ≤ rho*W V S M rStar) :
    (n : ℝ) ≤ rho*V + (rho*rStar)*S + M + 1 := by
  unfold W at h
  linarith [congrArg (fun x : ℝ => x*M) critical_scale,
    congrArg (fun x : ℝ => x*rStar) critical_scale]

theorem surface_coefficient : rho*rStar = Real.sqrt (Real.sqrt 2/π) := by
  have h := rho_pos
  have hr : 0 < rStar := by linarith [rStar_bounds.1]
  rw [← Real.sqrt_sq (show 0 ≤ rho*rStar by positivity),mul_pow]
  congr 1
  change rho^2*rStar^2 = rho/π
  rw [eq_div_iff pi_pos.ne']
  linarith [congrArg (fun x : ℝ => rho*x) critical_scale]

/-- Algebraic check of equality for a straight chain. -/
theorem chain_equality (n : ℕ) (r : ℝ) :
    W 0 0 ((n : ℝ)-1) r = chain n r := by
  unfold W chain
  ring

end
end Liu.B
