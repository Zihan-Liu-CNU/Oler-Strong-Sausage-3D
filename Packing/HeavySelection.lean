module

public import Packing.SiteCriterion
public import Packing.Bridge
public import Packing.Coverage

/-! ## VerifiedInterval — Propagating validity checks back through the local computation -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Liu.Checks
open I Liu.Link Liu.Link.Layers Real
variable {x y z r s m a d : ℝ} {u v : I} {k n j N : ℕ}

namespace I
def Safe (u : I) (x : ℝ) := u.valid = true → u.Contains x
theorem Contains.safe (h : u.Contains x) : u.Safe x := fun _ => h

theorem add_ok (h : (u+v).valid = true) : u.valid = true ∧ v.valid = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
theorem mul_ok (h : (u*v).valid = true) : u.valid = true ∧ v.valid = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
theorem sub_ok (h : (u-v).valid = true) : u.valid = true ∧ v.valid = true := by
  obtain ⟨hu,hv⟩ := add_ok (u := u) (v := -v) h
  exact ⟨hu,(Bool.and_eq_true_iff.mp hv).1⟩
theorem div_ok (h : (u/v).valid = true) : u.valid = true ∧ v.valid = true ∧ 0 < v.lo := by
  obtain ⟨hu,hv⟩ := mul_ok (u := u) (v := invPos v) h
  obtain ⟨hh,hp⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1
  exact ⟨hu,hh,of_decide_eq_true hp⟩
theorem mn_ok (h : (mn u v).valid = true) : u.valid = true ∧ v.valid = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
theorem mx_ok (h : (mx u v).valid = true) : u.valid = true ∧ v.valid = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

theorem Safe.add (h : u.Safe x) (g : v.Safe y) : (u+v).Safe (x+y) :=
  fun ok => (h (add_ok ok).1).add (g (add_ok ok).2)
theorem Safe.sub (h : u.Safe x) (g : v.Safe y) : (u-v).Safe (x-y) :=
  fun ok => (h (sub_ok ok).1).sub (g (sub_ok ok).2)
theorem Safe.mul (h : u.Safe x) (g : v.Safe y) : (u*v).Safe (x*y) :=
  fun ok => (h (mul_ok ok).1).mul (g (mul_ok ok).2)
theorem Safe.div (h : u.Safe x) (g : v.Safe y) : (u/v).Safe (x/y) :=
  fun ok => (h (div_ok ok).1).div (g (div_ok ok).2.1) (div_ok ok).2.2
theorem Safe.pow (h : u.Safe x) (k : ℕ) : (u^k).Safe (x^k) := by
  intro ok
  apply Contains.pow
  apply h
  cases k with
  | zero =>
    change ((1:I).valid && u.valid) = true at ok
    exact (Bool.and_eq_true_iff.mp ok).2
  | succ k => exact (mul_ok (u := u^k) (v := u) ok).2
theorem Safe.sqrt (h : u.Safe x) : (root u).Safe (√x) := fun ok =>
  (h (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).root_sound ok
theorem Safe.min (h : u.Safe x) (g : v.Safe y) : (mn u v).Safe (min x y) :=
  fun ok => (h (mn_ok ok).1).mn (g (mn_ok ok).2)
theorem Safe.max (h : u.Safe x) (g : v.Safe y) : (mx u v).Safe (max x y) :=
  fun ok => (h (mx_ok ok).1).mx (g (mx_ok ok).2)
theorem Safe.guard (h : u.Safe x) (b : Bool) : (u.guardBy b).Safe x :=
  fun ok => h (Bool.and_eq_true_iff.mp ok).1
theorem Safe.gt (h : u.Safe x) (g : v.Safe y) (ok : I.gt u v = true) : y < x := by
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  exact gt_sound (h hu) (g hv) ok
theorem Safe.congr (h : u.Safe x) (he : x = y) : u.Safe y := he ▸ h
theorem Contains.ordered (h : u.Contains x) (g : v.Contains y) (he : u.hi ≤ v.lo) : x ≤ y :=
  (mul_le_mul_iff_left₀ scale_pos).mp
    (h.2.trans ((show (u.hi:ℝ) ≤ v.lo by exact_mod_cast he).trans g.1))
end I

theorem n0 : (0:I).Safe 0 := by simpa using! (number 0).safe
theorem n1 : (1:I).Safe 1 := one_mem.safe
theorem n2 : (2:I).Safe 2 := by simpa using! (number 2).safe
theorem n3 : (3:I).Safe 3 := by simpa using! (number 3).safe
theorem n4 : (4:I).Safe 4 := by simpa using! (number 4).safe
theorem n5 : (5:I).Safe 5 := by simpa using! (number 5).safe
theorem n9 : (9:I).Safe 9 := by simpa using! (number 9).safe
theorem n12 : (12:I).Safe 12 := by simpa using! (number 12).safe
theorem n50 : (50:I).Safe 50 := by simpa using! (number 50).safe
theorem n180 : (180:I).Safe 180 := by simpa using! (number 180).safe
theorem d0065 : (0.065:I).Safe 0.065 := by
  apply (ofQ_sound (0.065:ℚ)).safe.congr
  norm_num
theorem d013 : (0.13:I).Safe 0.13 := by
  apply (ofQ_sound (0.13:ℚ)).safe.congr
  norm_num
theorem d026 : (0.26:I).Safe 0.26 := by
  apply (ofQ_sound (0.26:ℚ)).safe.congr
  norm_num
theorem d005514 : (0.05514:I).Safe 0.05514 := by
  apply (ofQ_sound (0.05514:ℚ)).safe.congr
  norm_num
theorem d0425 : (0.425:I).Safe 0.425 := by
  apply (ofQ_sound (0.425:ℚ)).safe.congr
  norm_num
theorem d107418 : (1.07418:I).Safe 1.07418 := by
  apply (ofQ_sound (1.07418:ℚ)).safe.congr
  norm_num
theorem d0003 : (0.003:I).Safe 0.003 := by
  apply (ofQ_sound (0.003:ℚ)).safe.congr
  norm_num
theorem d0006 : (0.006:I).Safe 0.006 := by
  apply (ofQ_sound (0.006:ℚ)).safe.congr
  norm_num
theorem d0008 : (0.008:I).Safe 0.008 := by
  apply (ofQ_sound (0.008:ℚ)).safe.congr
  norm_num
theorem coefA : A.Safe Flux.A₀ := n1.add (n12.mul b_mem.safe)
theorem coefR : R.Safe Oler.R := R_mem.safe
theorem coefAc : ac.Safe a₀ := ((n2.mul pi_mem.safe).mul (n1.sub coefR))
theorem coefH : (2*pi*(1-t)).Safe h₀ :=
  (n2.mul pi_mem.safe).mul (n1.sub t_mem.safe)
end Liu.Checks
end
end

/-! ## GroupParams — Six real coefficients for each radius group -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Liu.Checks
open I Liu.Link Liu.Link.Layers Real
variable {x y z r s m a d : ℝ} {u v : I} {k n j N : ℕ}

open Two

theorem target_mem (n : ℕ) : (target n).Safe (B.p n) := by
  rw [target,B.p_formula]
  simp only [beq_iff_eq]
  split_ifs <;> first | exact n0 | exact d0003 | exact d0006 | exact d0008

theorem bounds_group (hg : (k,j) ∈ groups) (hl : k ≤ n) (hu : j = 0 ∨ n ≤ j) :
    4 ≤ k ∧ (k < 18 → n = k) := by
  have h : groups.all (fun g => decide (4 ≤ g.1 ∧ (g.1 < 18 → g.2 = g.1))) = true := by decide
  obtain ⟨ha,hb⟩ : 4 ≤ k ∧ (k < 18 → j = k) :=
    of_decide_eq_true (List.all_eq_true.mp h (k,j) hg)
  exact ⟨ha,by intro hs; have := hb hs; omega⟩

theorem target_group (hg : (k,j) ∈ groups) (hl : k ≤ n) (hu : j = 0 ∨ n ≤ j) :
    (target k).Safe (B.p n) := by
  apply (target_mem k).congr
  have hb := (bounds_group hg hl hu).2
  by_cases h : k < 18
  · rw [hb h]
  rw [B.p_formula,B.p_formula]
  split_ifs <;> first | rfl | omega

structure Group (k j n : ℕ) (r a d : ℝ) : Prop where
  mem : (k,j) ∈ groups
  lo : k ≤ n
  hi : j = 0 ∨ n ≤ j
  small : (radius j).Safe a
  big : (radius k).Safe d
  base : B.rStar ≤ a
  left : a ≤ r
  right : r ≤ d
  top : d ≤ 0.496

theorem group_exists (hn : 4 ≤ n) (hr : B.Threshold n r) :
    ∃ k j a d, Group k j n r a d := by
  obtain ⟨k,j,hg,h₁,h₂⟩ := groups_cover hn
  have hk := (bounds_group hg h₁ h₂).1
  obtain ⟨ha,hb⟩ := group_radii hg
  obtain ⟨d,hd,_⟩ := B.threshold_unique (show 1 ≤ k by omega)
  have hu := (B.radius_four hk hd).le
  have hl := radius_antitone (by omega) h₁ hd hr
  split at hb
  · exact ⟨k,j,B.rStar,d,hg,h₁,h₂,hb.safe,(ha d hd).safe,le_rfl,
      (B.threshold_above_star (by omega) hr).le,hl,hu⟩
  obtain ⟨a,h,_⟩ := B.threshold_unique (show 1 ≤ j by omega)
  exact ⟨k,j,a,d,hg,h₁,h₂,(hb a h).safe,(ha d hd).safe,
    (B.threshold_above_star (by omega) h).le,radius_antitone (by omega) (by omega) hr h,hl,hu⟩

theorem safeY (h : u.Safe x) :
    ((2*A*(1-R)-4*b-pi*rt2*u^2*(1-2*u/3))/(4*pi)).Safe (Ycoef x) := by
  apply ((((n2.mul coefA).mul (n1.sub coefR)).sub (n4.mul b_mem.safe)).sub
    (((pi_mem.safe.mul rt2_mem.safe).mul (h.pow 2)).mul (n1.sub ((n2.mul h).div n3)))).div
      (n4.mul pi_mem.safe) |>.congr
  unfold Ycoef factorR
  change (2*Flux.A₀*(1-Oler.R)-4*Oler.b-π*B.rho*x^2*(1-2*x/3))/(4*π) = _
  ring

namespace Group
variable (g : Group k j n r a d)
include g

theorem sx : (constants k j).X.Safe (Xcoef d) := by
  apply (((coefA.sub (((pi_mem.safe.mul rt2_mem.safe).mul g.big).mul g.big)).sub
    (n2.mul b_mem.safe)).div ((n4.mul pi_mem.safe).mul coefR)).congr
  rw [Xcoef,factorR]
  change (Flux.A₀-π*B.rho*d*d-2*Oler.b)/(4*π*Oler.R) = _
  ring

theorem sy : (constants k j).Yl.Safe (Ycoef d) := safeY g.big
theorem sy' : (constants k j).Yh.Safe (Ycoef a) := safeY g.small

theorem se : (constants k j).e.Safe (B.excess d) := by
  apply ((((pi_mem.safe.mul rt2_mem.safe).mul g.big).mul g.big).sub n1).congr
  unfold B.excess
  ring

theorem sp : (constants k j).P.Safe (P₀ a) := by
  apply (((((n4.mul pi_mem.safe).mul rt2_mem.safe).mul (g.small.pow 3))).div n3).congr
  unfold P₀ factorR
  ring

theorem sf : (constants k j).F.Safe (Flux.unitValue a) := by
  apply (((((rt2_mem.safe.mul pi_mem.safe).mul g.small).mul g.small).mul
    (n1.sub ((n4.mul g.small).div n3))).sub (coefA.mul (n1.sub coefR))).add
      (n2.mul b_mem.safe) |>.congr
  unfold Flux.unitValue factorR delta
  change B.rho*π*a*a*(1-4*a/3)-Flux.A₀*(1-Oler.R)+2*Oler.b = _
  ring

end Group
end Liu.Checks
end
end

/-! ## DepthInterval — Interval lower bound on insertion depth at and around the weight-nine transition -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Liu.Checks
open I Liu.Link Liu.Link.Layers Real
variable {x y z r s m a d : ℝ} {u v : I} {k n j N : ℕ}

namespace H
open Depth

theorem angle_mono (hx : 0 < x) (h : x ≤ y) : angle x ≤ angle y := by
  have hy := hx.trans_le h
  have h₂ : x^2 ≤ y^2 := by gcongr
  unfold angle height
  apply sub_le_sub (by gcongr)
  apply sqrt_le_sqrt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₂]

theorem angle_eq (hx : 0 < x) :
    x/2*√(1-1/(3*x*x))-1/(√3*x)*√(1-x*x/4) = angle x := by
  have he : x*√(1-1/(3*x*x)) = height x := by
    unfold height
    calc
      _ = √(x^2)*√(1-1/(3*x*x)) := by rw [Real.sqrt_sq hx.le]
      _ = _ := by rw [← Real.sqrt_mul (sq_nonneg x)]; congr 1; field_simp
  have he' : √(1-x*x/4)/(√3*x) = √((1-x^2/4)/(3*x^2)) := by
    rw [Real.sqrt_div' _ (by positivity),Real.sqrt_mul (by norm_num),Real.sqrt_sq hx.le,pow_two]
  rw [Depth.angle,← he,← he']
  ring

theorem lower (hl : 0 ≤ x) (hm : x ≤ m) :
    min 0.065 (max 0 (angle (edge x))) ≤ Depth.depth m := by
  have he : 0 < edge x := by unfold edge; linarith
  unfold Depth.depth
  split
  next h =>
    have ha : angle 1 ≤ 0 := by
      apply sub_nonpos.mpr
      rw [height,← sq_le_sq₀ (by positivity) (by positivity),
        div_pow,sq_sqrt (by norm_num),sq_sqrt (by norm_num)]
      norm_num
    have hb := (angle_mono he (by unfold edge; linarith : edge x ≤ 1)).trans ha
    exact min_le_of_right_le (max_le le_rfl hb)
  exact min_le_min le_rfl (max_le_max le_rfl (angle_mono he (by unfold edge; linarith)))

theorem safeAngle (h : u.Safe x) (hx : 0 < x) :
    (u/2*root (1-1/(3*u*u))-1/(rt3*u)*root (1-u*u/4)).Safe (angle x) := by
  exact (((h.div n2).mul (n1.sub (n1.div ((n3.mul h).mul h))).sqrt).sub
    ((n1.div (rt3_mem.safe.mul h)).mul (n1.sub ((h.mul h).div n4)).sqrt)).congr (angle_eq hx)

theorem safeDepth (h : u.Safe x) (hl : 0 ≤ x) (hm : x ≤ m) :
    ∃ w, (Checks.depth u).Safe w ∧ 0 ≤ w ∧ w ≤ Depth.depth m := by
  rw [Checks.depth]
  split
  · exact ⟨0,n0,le_rfl,(depth_bounds _).1⟩
  have he : (1+0.26*(u-9)/3).Safe (edge x) := n1.add ((d026.mul (h.sub n9)).div n3)
  exact ⟨_,d0065.min (n0.max (safeAngle he (by unfold edge; linarith))),
    le_min (by norm_num) (le_max_left ..),lower hl hm⟩

theorem safeGain (h : u.Safe x) (hl : 0 ≤ x) (hm : x ≤ m)
    {intr : Bool} (hz : 2*Depth.depth m ≤ z) (hi : intr = true → 0.13 ≤ z) :
    ∃ w, (if intr then (0.13:I) else 2*Checks.depth u).Safe w ∧ 0 ≤ w ∧ w ≤ z := by
  split
  next he => exact ⟨_,d013,by norm_num,hi he⟩
  obtain ⟨w,hw,hw',hw''⟩ := safeDepth h hl hm
  exact ⟨_,n2.mul hw,by positivity,by linarith⟩
end H
end Liu.Checks
end
end

/-! ## AngleInterval — Cap expansion by trigonometry with truncation at full spherical coverage -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Liu.Checks
open I Liu.Link Liu.Link.Layers Real
variable {x y z r s m a d : ℝ} {u v : I} {k n j N : ℕ}

def limit (d : ℝ) := 2*π*(1+cos d)

theorem beta_limit (hd : 0 ≤ d) (hd' : d ≤ π) : beta (limit d) = π-d := by
  rw [limit,beta,mul_div_cancel_left₀ _ (by positivity),show 1-(1+cos d) = -cos d by ring,
    arccos_neg,arccos_cos hd hd']

theorem limit_top (d : ℝ) : limit d ≤ 4*π := by
  unfold limit
  linarith only [mul_le_mul_of_nonneg_left (cos_le_one d) pi_pos.le]

theorem enlarge_safe {c i : I} (hs : u.Safe s) (hl : 0 ≤ s)
    (hc : c.Safe (cos a)) (hi : i.Safe (sin a))
    (hd : Graph.theta ≤ a) (hd' : a ≤ π) (hu : s ≤ limit (a-Graph.theta)) :
    (enlarge u c i).Safe (grow (a-Graph.theta) s) := by
  have h := beta_mono hu
  rw [beta_limit (by linarith) (by unfold Graph.theta; linarith [pi_pos])] at h
  have hw := hu.trans (limit_top _)
  have hv := n1.sub (hs.div (n2.mul pi_mem.safe))
  have ht : t.Safe (cos Graph.theta) := t_mem.safe
  have hq : q.Safe (sin Graph.theta) := q_mem.safe
  apply ((n2.mul pi_mem.safe).mul ((n1.sub (hv.mul ((hc.mul ht).add (hi.mul hq)))).add
    ((n1.sub (hv.mul hv)).sqrt.mul ((hi.mul ht).sub (hc.mul hq))))).congr
  rw [Layers.grow,min_eq_right (by linarith),cos_add,cos_sub,sin_sub,beta_cos hl hw,
    beta,sin_arccos,pow_two]
  ring

theorem gap_ub : gap ≤ π := by unfold gap Graph.theta; linarith [pi_pos]

theorem limit_safe : (2*pi*(1+R*t+R*q)).Safe (limit gap) := by
  apply ((n2.mul pi_mem.safe).mul ((n1.add (coefR.mul t_mem.safe)).add (coefR.mul q_mem.safe))).congr
  rw [limit,gap,cos_sub,ArcTube.quarter,show sin (π/4) = Oler.R from sin_pi_div_four]
  unfold Graph.theta
  ring

theorem upper_safe (hs : u.Safe s) (hl : 0 ≤ s) (hu : s ≤ limit gap) :
    (4*pi-enlarge u R R).Safe (upper s) :=
  (n4.mul pi_mem.safe).sub (enlarge_safe hs hl
    (show R.Safe (cos (π/4)) from coefR.congr ArcTube.quarter.symm)
    (coefR.congr sin_pi_div_four.symm) (sub_nonneg.mp gap_pos) (by linarith [pi_pos]) hu)

theorem normal_safe (hs : u.Contains s) (hl : 0 ≤ s) :
    (if u.lo < (2*pi*(1+q)).hi then 4*pi-enlarge (mn u (2*pi*(1+q))) 0 1 else (0:I)).Safe
      (normalUpper s) := by
  let d := π/2-Graph.theta
  have hd : 0 ≤ d := by unfold d Graph.theta; linarith [pi_pos]
  have hd' : d ≤ π := by unfold d Graph.theta; linarith [pi_pos]
  have hh : (2*pi*(1+q)).Contains (limit d) := by
    rw [show limit d = 2*π*(1+sin Graph.theta) by rw [limit,cos_pi_div_two_sub]]
    exact ((n2 (by decide)).mul pi_mem).mul (one_mem.add q_mem)
  have ht : 0 ≤ limit d := by
    unfold limit
    exact mul_nonneg (by positivity) (by linarith [neg_one_le_cos d])
  have he (h : limit d ≤ s) : normalUpper s = 0 := by
    have hh' := beta_mono h
    rw [beta_limit hd hd'] at hh'
    change 4*π-grow d s = 0
    rw [Layers.grow,min_eq_left (by linarith),cos_pi]
    ring
  split
  · have h := (n4.mul pi_mem.safe).sub (enlarge_safe (hs.safe.min hh.safe)
      (le_min hl ht) (n0.congr cos_pi_div_two.symm) (n1.congr sin_pi_div_two.symm)
      (sub_nonneg.mp hd) (by linarith [pi_pos]) (min_le_right ..))
    apply h.congr
    rcases le_total s (limit d) with h'|h'
    · rw [min_eq_left h']; rfl
    rw [min_eq_right h',he h',Layers.grow,beta_limit hd hd',min_eq_left (by unfold d; linarith),cos_pi]
    ring
  next h => exact n0.congr (he (hh.ordered hs (le_of_not_gt h))).symm

theorem angles_ok (hs : u.Safe s) (h : (angles u).1.valid = true) :
    h₀ < s ∧ s < limit gap ∧ (angles u).1.Contains (upper s) ∧
      (angles u).2.Safe (normalUpper s) := by
  have hh : gt u (2*pi*(1-t)) = true ∧ gt (2*pi*(1+R*t+R*q)) u = true := by
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    exact ⟨(Bool.and_eq_true_iff.mp h₁).1,h₂⟩
  have hl := hs.gt coefH hh.1
  have hu := limit_safe.gt hs hh.2
  have hu' := hs (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh.1).1).1
  have hp := (hpos.trans hl).le
  exact ⟨hl,hu,upper_safe hs hp hu.le (Bool.and_eq_true_iff.mp h).1,
    (normal_safe hu' hp).guard _⟩

end Liu.Checks
end
end

/-! ## IsoInterval — Three real components of isoTerms in Section 13 -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Liu.Checks
open I Liu.Link Liu.Link.Layers Real
variable {x y z r s m a d : ℝ} {u v : I} {k n j N : ℕ}

def jcoef (x : ℝ) := (x/Oler.R^3-closedJ x)/(4*π)
def vcoef (x : ℝ) := √(2*(x*(4*π-x)))/(4*π)

def isoRight (u w : I) (split : Bool) :=
  if split then
    let h := 2*pi*(1-t)
    (4*pi-enlarge (u-h) R R-ac).guardBy (gt u (2*h))
  else mn ac w

theorem iso_right {w : I} {split : Bool} (hu : u.Safe s) (hw : w.Safe (upper s))
    (hs : s ≤ limit gap) :
    (isoRight u w split).Safe (if split then splitUpper s else min a₀ (upper s)) := by
  unfold isoRight
  split
  · intro ok
    have h : gt u (2*(2*pi*(1-t))) = true := (Bool.and_eq_true_iff.mp ok).2
    have h' := hu.gt (n2.mul coefH) h
    have hc := upper_safe (hu.sub coefH) (by linarith [hpos]) (by linarith [hpos])
    exact ((hc.sub coefAc).congr (by unfold upper splitUpper; ring))
      (Bool.and_eq_true_iff.mp ok).1
  exact coefAc.min hw

def axisI (u : I) :=
  let x := 1-u/(2*pi)
  let y := root (mx 0 (1-x*x))
  (mn R (R*(x-y)),R*(x+y))

theorem axis_safe (hu : u.Safe x) (hx : 0 ≤ x) (hx' : x ≤ 5) :
    (axisI u).1.Safe (alpha x) ∧ (axisI u).2.Safe (eta x) := by
  have hw : x ≤ 4*π := by linarith [pi_gt_three]
  have h := (n1.sub (hu.div (n2.mul pi_mem.safe))).congr (beta_cos hx hw).symm
  have h' := (n0.max (n1.sub (h.mul h))).sqrt
  have hy : √(max 0 (1-cos (beta x)*cos (beta x))) = sin (beta x) := by
    rw [show 1-cos (beta x)*cos (beta x) = sin (beta x)^2 by
      linarith [sin_sq_add_cos_sq (beta x)],max_eq_right (sq_nonneg _),
      sqrt_sq (show 0 ≤ sin (beta x) from sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _))]
  have ha : alpha x ≤ Oler.R := (le_max_right _ _).trans (cutoff_range hx').2
  have ht : sin (π/4) = Oler.R := sin_pi_div_four
  constructor
  · apply (coefR.min (coefR.mul (h.sub (h'.congr hy)))).congr
    rw [show Oler.R*(cos (beta x)-sin (beta x)) = alpha x by
      rw [alpha,cos_add,ArcTube.quarter,ht]; ring,min_eq_right ha]
  apply (coefR.mul (h.add (h'.congr hy))).congr
  rw [eta,sin_add,ArcTube.quarter,ht]; ring

def primitiveI (u v : I) :=
  (1-(axisI u).1*v^3)/(root (1-v*v))^3-3*(axisI u).2/(2*(1-v*v))

theorem primitive_safe (hu : u.Safe x) (hx : 0 ≤ x) (hx' : x ≤ 5) (hv : v.Safe y) :
    (primitiveI u v).Safe (G x y) := by
  obtain ⟨ha,hb⟩ := axis_safe hu hx hx'
  have hd := n1.sub (hv.mul hv)
  apply (((n1.sub (ha.mul (hv.pow 3))).div (hd.sqrt.pow 3)).sub
    ((n3.mul hb).div (n2.mul hd))).congr
  rw [G,pow_two]

def jI (u : I) :=
  (u/R^3-2*pi*(primitiveI u R-primitiveI u (mx 0 (axisI u).1)))/(4*pi)

theorem j_safe (hu : u.Safe x) (hx : 0 ≤ x) (hx' : x ≤ 5) : (jI u).Safe (jcoef x) :=
  ((hu.div (coefR.pow 3)).sub ((n2.mul pi_mem.safe).mul
    ((primitive_safe hu hx hx' coefR).sub
      (primitive_safe hu hx hx' (n0.max (axis_safe hu hx hx').1))))).div (n4.mul pi_mem.safe)

def vI (u : I) := root (mx 0 (2*u*(4*pi-u)))/(4*pi)

theorem v_safe (hu : u.Safe x) (hx : 0 ≤ x) (hx' : x ≤ 5) : (vI u).Safe (vcoef x) := by
  have h : 0 ≤ 4*π-x := by linarith [pi_gt_three]
  apply ((n0.max ((n2.mul hu).mul ((n4.mul pi_mem.safe).sub hu))).sqrt.div
    (n4.mul pi_mem.safe)).congr
  rw [max_eq_right (by positivity : 0 ≤ 2*x*(4*π-x)),mul_assoc,vcoef]

theorem iso_ok {w : I} {split : Bool} (hu : u.Safe s) (hw : w.Safe (upper s))
    (hs : s ≤ limit gap) (hx : x = if split then splitUpper s else min a₀ (upper s))
    (hv : (isoTerms u w split).1.valid = true) :
    let e := isoTerms u w split
    max x 0 < 5 ∧ e.1.Safe (max x 0) ∧ e.2.1.Safe (jcoef (max x 0)) ∧
      e.2.2.Safe (vcoef (max x 0)) := by
  let a := mx (isoRight u w split) 0
  have ha : a.Safe (max x 0) := ((iso_right hu hw hs).congr hx.symm).max n0
  have hl := n5.gt ha (show gt 5 a = true from (Bool.and_eq_true_iff.mp hv).2)
  exact ⟨hl,ha.guard _,j_safe ha (le_max_right ..) hl.le,v_safe ha (le_max_right ..) hl.le⟩

end Liu.Checks
end
end

/-! ## ScoreOrder — Monotonicity in the endpoint coefficients and radius parameters -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Liu.Checks
open I Liu.Link Liu.Link.Layers Real
variable {x y z r s m a d : ℝ} {u v : I} {k n j N : ℕ}


open MeasureTheory Two
theorem jcoef_nn (hx : 0 ≤ x) (hx' : x ≤ 5) : 0 ≤ jcoef x := by
  have hle : debit B.rStar x ≤ (∫ t in Set.Icc 0 Oler.R, rate B.rStar t*x) := by
    apply setIntegral_mono_on (eroded_integrable ..)
      (((rate_cont B.rStar).integrableOn_compact isCompact_Icc).mul_const x) measurableSet_Icc
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (rate_nn le_rfl ht.1)
    have hr : arccos Oler.R = π/4 := by
      rw [← ArcTube.quarter,arccos_cos (by positivity) (by linarith [pi_pos])]
    have hd := arccos_le_arccos ht.2
    rw [hr] at hd
    have hc := cos_le_cos_of_nonneg_of_le_pi (le_max_right (beta x-(arccos t-π/4)) 0)
      (show beta x ≤ π from arccos_le_pi _)
      (max_le (by linarith) (arccos_nonneg _))
    calc
      erosion x t ≤ 2*π*(1-cos (beta x)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hc _) (by positivity)
      _ = x := by rw [half_square,beta_area hx (by linarith [pi_gt_three])]
  rw [debit_closed _ hx', integral_mul_const, (moments _).1] at hle
  have hp : 0 < P₀ B.rStar := by
    have h : 0 < B.rStar := by linarith [B.rStar_bounds.1]
    have := B.rho_pos
    unfold P₀ factorR
    positivity
  apply div_nonneg _ (by positivity)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero]
  rw [mul_sub,show P₀ B.rStar * (x / Oler.R ^ 3) = P₀ B.rStar / Oler.R ^ 3 * x by ring]
  linarith only [hle,mul_nonneg hp.le hx]

theorem ac_nn : 0 ≤ a₀ := mul_nonneg (by positivity) (by linarith [Flux.rRange.2])

theorem area_sign (hs : h₀ ≤ s) : a₀ ≤ grow gap s ∧ normalUpper s ≤ 2*π := by
  refine ⟨grow_h ▸ grow_mono gap_pos hs,?_⟩
  have hn := grow_mono (d := π/2-Graph.theta) (by unfold Graph.theta; linarith [pi_pos]) hs
  rw [show grow (π/2-Graph.theta) h₀ = 2*π by
    rw [Layers.grow,beta_h,add_sub_cancel,min_eq_right (by linarith [pi_pos]),cos_pi_div_two]; ring] at hn
  unfold normalUpper
  linarith

theorem factors (ha : B.rStar ≤ a) (hr : a ≤ d) (hd : d ≤ 0.496) :
    Xcoef d ≤ Xcoef a ∧ Ycoef d ≤ Ycoef a ∧ B.excess a ≤ B.excess d ∧
      P₀ a ≤ P₀ d ∧ Flux.unitValue a ≤ Flux.unitValue d := by
  have ha' : 0 ≤ a := by linarith [B.rStar_bounds.1]
  have he : d ≤ 1/2 := by linarith
  have hf : factorR a ≤ factorR d := by
    simpa using Flux.monotone (c := 0) ha' hr he le_rfl (by norm_num)
  refine ⟨div_le_div_of_nonneg_right (by linarith only [hf]) denominator.1.le,
    div_le_div_of_nonneg_right ?_ (by positivity),sub_le_sub hf le_rfl,?_,?_⟩
  · linarith only [Flux.monotone (c := 2/3) ha' hr he (by norm_num) (by norm_num)]
  · have h : 0 ≤ factorR d := by have := B.rho_pos; unfold factorR; positivity
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hf (by norm_num))
      hr ha' (by positivity)) (by norm_num)
  · unfold Flux.unitValue delta
    linarith only [Flux.monotone (c := 4/3) ha' hr he (by norm_num) le_rfl]

end Liu.Checks
end
end

/-! ## ScoreInterval — Three real inequalities from strict comparisons at leaf intervals -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Liu.Checks
open I Liu.Link Liu.Link.Layers Real
variable {x y z r s m a d : ℝ} {u v : I} {k n j N : ℕ}


open Two
variable {w H : ℝ} {U V W Z c : I}

theorem I.gt_mn (h : gt (mn U V) c = true) : gt U c = true ∧ gt V c = true := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hh,hc⟩ := Bool.and_eq_true_iff.mp h₁
  obtain ⟨hu,hv⟩ := mn_ok hh
  have h' : c.hi < min U.lo V.lo := of_decide_eq_true h₂
  simp only [gt,hu,hv,hc,Bool.true_and,decide_eq_true_eq]
  exact lt_min_iff.mp h'

def endsI (g : Constants) (h z : I) (e : I × I × I) :=
  let base := b*(12-h)-g.e
  mn base (base+g.P*e.2.1+g.F*e.2.2+(z-A)*e.1/(4*pi))

def valI (g : Constants) (h z U N : I) :=
  let val := g.X*(4*pi-U-ac)-b*(h-1)-mn g.Yh 0*(2*pi-N)-mx 0 g.Yh*2*pi
  val+z*ac/(4*pi)

def pairI (g : Constants) (h U : I) := g.X*(4*pi-U-ac)-b*(h-1)+mn 0 g.Yl*50*pi/180

theorem ends_ok {g : Constants} {e : I × I × I} (h : gt (endsI g V W e) c = true) :
    e.1.valid = true := by
  have h' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (I.gt_mn h).2).1).1
  exact (mul_ok (div_ok (add_ok h').2).1).2

theorem b_nn : 0 ≤ Oler.b := by linarith [Flux.bRange.1]

namespace Group
variable (g : Group k j n r a d)
include g

theorem tgt : (target k).Safe (B.p n) := target_group g.mem g.lo g.hi

theorem ends {e : I × I × I} (hv : V.Safe H) (hz : Z.Safe w)
    (hm : m ≤ H) (hw : w ≤ z) (hx : 0 ≤ x) (hx' : x < 5)
    (he : e.1.Safe x) (hj : e.2.1.Safe (jcoef x)) (hf : e.2.2.Safe (vcoef x))
    (h : gt (endsI (constants k j) V Z e) (target k) = true) :
    B.p n ≤ endTest r m x z := by
  have hl := factors g.base g.left (g.right.trans g.top)
  have hu := factors (g.base.trans g.left) g.right g.top
  have hb := ((show b.Safe Oler.b from b_mem.safe).mul (n12.sub hv)).sub g.se
  have hc := (((hb.add (g.sp.mul hj)).add (g.sf.mul hf)).add
    (((hz.sub coefA).mul he).div (n4.mul pi_mem.safe)))
  have hlb := (hb.min hc).gt g.tgt h
  have hbase := sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub_left hm 12) b_nn) hu.2.2.1
  have h₁ := mul_le_mul_of_nonneg_right hl.2.2.2.1 (jcoef_nn hx hx'.le)
  have h₂ := mul_le_mul_of_nonneg_right hl.2.2.2.2 (show 0 ≤ vcoef x by unfold vcoef; positivity)
  have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub hw (le_refl Flux.A₀)) hx) (show 0 ≤ 4*π by positivity)
  rw [endTest,correction_closed _ _ hx'.le, ← min_add_add_left,add_zero]
  apply hlb.le.trans
  apply min_le_min hbase
  unfold jcoef vcoef at *
  linarith only [hbase,h₁,h₂,h₃]

theorem large (hv : V.Safe H) (hz : Z.Safe w) (hu : U.Safe (upper s))
    (hn : W.Safe (normalUpper s)) (hs : h₀ ≤ s) (hm : m ≤ H) (hw : w ≤ z)
    (h : gt (valI (constants k j) V Z U W) (target k) = true) :
    B.p n ≤ largeTest r m s z := by
  have hl := (factors g.base g.left (g.right.trans g.top)).2.1
  have hd := (factors (g.base.trans g.left) g.right g.top).1
  have hv' := ((g.sx.mul (((n4.mul pi_mem.safe).sub hu).sub coefAc)).sub
    ((show b.Safe Oler.b from b_mem.safe).mul (hv.sub n1)))
  have he := ((hv'.sub ((g.sy'.min n0).mul ((n2.mul pi_mem.safe).sub hn))).sub
    (((n0.max g.sy').mul n2).mul pi_mem.safe)).add
      ((hz.mul coefAc).div (n4.mul pi_mem.safe))
  apply (he.gt g.tgt h).le.trans
  have ha := area_sign hs
  have h₁ := mul_le_mul_of_nonneg_right hd (show 0 ≤ 4*π-upper s-a₀ by
    unfold upper; linarith only [ha.1])
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub hm (le_refl 1)) b_nn
  have h₃ := mul_le_mul_of_nonneg_right (min_le_min hl (le_refl 0)) (sub_nonneg.mpr ha.2)
  have h₄ := mul_le_mul_of_nonneg_left (max_le_max hl (le_refl 0)) (show 0 ≤ 2*π by positivity)
  have h₅ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw ac_nn)
    (show 0 ≤ 4*π by positivity)
  rw [max_comm (0:ℝ),largeTest]
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem pair (hv : V.Safe H) (hu : U.Safe (upper s)) (hs : h₀ ≤ s)
    (hm : m ≤ H) (h : gt (pairI (constants k j) V U) (target k) = true) :
    B.p n ≤ Xcoef r*(Layers.grow gap s-a₀)-Oler.b*(m-1)+penalty r := by
  have hd := factors (g.base.trans g.left) g.right g.top
  have hv' := ((g.sx.mul (((n4.mul pi_mem.safe).sub hu).sub coefAc)).sub
    ((show b.Safe Oler.b from b_mem.safe).mul (hv.sub n1))).add ((((n0.min g.sy).mul n50).mul pi_mem.safe).div n180)
  apply (hv'.gt g.tgt h).le.trans
  rw [upper,sub_sub_cancel,penalty]
  have h₁ := mul_le_mul_of_nonneg_right hd.1 (sub_nonneg.mpr (area_sign hs).1)
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub hm (le_refl 1)) b_nn
  have h₃ := mul_le_mul_of_nonneg_right (min_le_min (le_refl 0) hd.2.1)
    (show 0 ≤ 50*π/180 by positivity)
  linarith only [h₁,h₂,h₃]

end Group

end Liu.Checks
end
end

/-! ## ScoreBranch — Branch semantics of the interval computation and a cap area bound -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Liu.Checks
open I Liu.Link Liu.Link.Layers Real
variable {x y z r s m a d : ℝ} {u v : I} {k n j N : ℕ}


def edges (k h : ℕ) : ℕ := if k == 2 then 1 else 3*k-6-h

def bound (t : Test) (m : ℝ) := graphLower t.k m (edges t.k t.gap)

theorem area_safe {t : Test} (hk : 2 ≤ t.k) (hu : u.Safe x) :
    (caparea t.k u t.gap).Safe (bound t x) := by
  have he : (↑(min (t.k-1) 7) : ℝ) = min ((t.k:ℝ)-1) 7 := by
    rw [Nat.cast_min,Nat.cast_sub (by omega)]; norm_num
  have ha := ((number _).safe).congr he
  exact ((d107418.mul (number t.k).safe).sub (d005514.mul (number (edges t.k t.gap)).safe)).sub
    (((d0425.mul d026).mul ha).mul ((number t.k).safe.sub hu))

theorem bound_mono {t : Test} (hk : 2 ≤ t.k) (hm : x ≤ m) : bound t x ≤ bound t m := by
  have hk' : (2:ℝ) ≤ t.k := by exact_mod_cast hk
  apply sub_le_sub le_rfl
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) (mul_nonneg
    (by norm_num) (le_min (by linarith) (by norm_num)))

def pickI (g : Constants) (t : Test) (l h : I) :=
  let s := caparea t.k l t.gap
  let U := (angles s).1
  let N := (angles s).2
  let z := if t.interior then (0.13:I) else 2*depth l
  if t.mode == .two then
    let extra := if t.k > 2 then 4*pi-U-ac else 2*R*(pi/3-0.24*(2-l))
    g.X*extra-b*(h-1)+mn 0 g.Yl*50*pi/180
  else
    let e := endsI g h z (isoTerms s U (t.mode == .split))
    if t.mode != .split && decide (U.hi ≥ ac.lo) then mn (valI g h z U N) e else e

theorem read_payment {g : Constants} {t : Test} {l h : ℚ}
    (ok : gt (payment g t l h) u = true) :
    gt (pickI g t (ofQ l) (ofQ h)) u = true ∧
      (angles (caparea t.k (ofQ l) t.gap)).1.valid = true := by
  let w := caparea t.k (ofQ l) t.gap
  let z := if t.interior then (0.13:I) else 2*depth (ofQ l)
  let h₀ := (g.ok && (angles w).1.valid && (angles w).2.valid && z.valid && decide (l ≤ h))
  have eq : payment g t l h = (pickI g t (ofQ l) (ofQ h)).guardBy h₀ := by
    dsimp only [payment, pickI, endsI, valI, h₀, w, z]
  rw [eq] at ok
  simp only [gt,guardBy,h₀,Bool.and_eq_true] at ok
  simp only [gt,Bool.and_eq_true]
  exact ⟨⟨⟨ok.1.1.1,ok.1.2⟩,ok.2⟩,ok.1.1.2.1.1.1.2⟩

theorem ac_le_hi (hu : u.Contains (upper s)) (ha : a₀ ≤ upper s) : ac.lo ≤ u.hi := by
  have hc : ac.Contains a₀ := ((n2 (by decide)).mul pi_mem).mul (one_mem.sub R_mem)
  have := (hc.1.trans (mul_le_mul_of_nonneg_right ha scale_pos.le)).trans hu.2
  exact_mod_cast this

theorem read_guard {e U : I} {mode : Mode}
    (hu : U.Contains (upper s))
    (h : gt (if mode != .split && decide (U.hi ≥ ac.lo) then mn u e else e) v = true) :
    gt e v = true ∧ (mode ≠ .split → a₀ ≤ upper s → gt u v = true) := by
  split at h
  · exact ⟨(I.gt_mn h).2,fun _ _ => (I.gt_mn h).1⟩
  next hh =>
    refine ⟨h,fun hm ha => (hh ?_).elim⟩
    simp [hm,ac_le_hi hu ha]

def W (t : Test) (s : ℝ) := if t.mode == .split then splitUpper s else min a₀ (upper s)

structure Verified (t : Test) (n : ℕ) (r m z s : ℝ) : Prop where
  pos : 0 < s
  area : s ≤ bound t m
  pair : t.mode = .two → B.p n ≤ Two.Xcoef r*(Layers.grow gap s-a₀) -
    Oler.b*(m-1)+Two.penalty r
  other : t.mode ≠ .two → (0 ≤ W t s → W t s < 5 ∧ B.p n ≤ endTest r m (W t s) z) ∧
    (t.mode ≠ .split → a₀ ≤ upper s → B.p n ≤ largeTest r m s z)

end Liu.Checks
end
end

/-! ## Leaf — Every accepted leaf covers all real weights in its interval -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Liu.Checks
open I Liu.Link Liu.Link.Layers Real
variable {x y z r s m a d : ℝ} {u v : I} {k n j N : ℕ}


theorem Group.leaf {l h : ℚ} {t : Test} (g : Group k j n r a d)
    (hk : 2 ≤ t.k) (hk' : t.mode = .two → 3 ≤ t.k)
    (hl : 0 ≤ l) (hlm : ↑l ≤ m) (hmh : m ≤ ↑h)
    (hz : 2*Depth.depth m ≤ z) (hi : t.interior = true → 0.13 ≤ z)
    (ho : gt (payment (constants k j) t l h) (target k) = true) :
    ∃ s, Verified t n r m z s := by
  obtain ⟨ok,ha⟩ := read_payment ho
  let u := caparea t.k (ofQ l) t.gap
  let s := bound t l
  let w := if t.interior then (0.13:I) else 2*depth (ofQ l)
  have hs : u.Safe s := area_safe hk (ofQ_sound l).safe
  obtain ⟨hs',ht,hU,hN⟩ := angles_ok hs ha
  obtain ⟨y,hy,_,hy'⟩ := H.safeGain (ofQ_sound l).safe (by exact_mod_cast hl) hlm hz hi
  have hw : w.Safe y := hy
  refine ⟨s,hpos.trans hs',bound_mono hk hlm,?_,?_⟩
  · intro he
    have h₂ : (t.mode == .two) = true := beq_iff_eq.mpr he
    have hn : t.k > 2 := hk' he
    simp only [pickI,h₂,ite_true,hn] at ok
    exact g.pair (ofQ_sound h).safe hU.safe hs'.le hmh ok
  intro he
  have h₂ : (t.mode == .two) = false := beq_eq_false_iff_ne.mpr he
  simp only [pickI,h₂,Bool.false_eq_true,ite_false] at ok
  obtain ⟨he',hm⟩ := read_guard hU ok
  refine ⟨?_,fun hne hc => g.large (ofQ_sound h).safe hw hU.safe hN hs'.le hmh hy' (hm hne hc)⟩
  intro hx
  have hd := iso_ok hs hU.safe ht.le (x := W t s) (split := (t.mode == .split)) rfl
    (ends_ok he')
  rw [max_eq_left hx] at hd
  exact ⟨hd.1,g.ends (ofQ_sound h).safe hw hmh hy' hx hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 he'⟩

theorem Group.run {t : Test} {l h : ℚ} (g : Group k j n r a d)
    (hk : 2 ≤ t.k) (hk' : t.mode = .two → 3 ≤ t.k)
    (hl : 0 ≤ l) (hlm : ↑l ≤ m) (hmh : m ≤ ↑h)
    (hz : 2*Depth.depth m ≤ z) (hi : t.interior = true → 0.13 ≤ z)
    (hj : (⟨t,l,h⟩ : Job) ∈ jobs k) :
    ∃ s, Verified t n r m z s := by
  obtain ⟨_,_,ha,_,hb,hc,hd⟩ := local_coverage g.mem hj m hlm hmh
  exact g.leaf hk hk' (hl.trans ha) hb hc hz hi hd

end Liu.Checks
end
end

/-! ## JobSelection — Choosing a certified closed interval by site and weighted graph counts -/
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Liu.Checks
open I Liu.Link Liu.Link.Layers Real
variable {x y z r s m a d : ℝ} {u v : I} {k n j N : ℕ}


deriving instance DecidableEq for Test
deriving instance DecidableEq for Job

def RegularJobs (k i : ℕ) : Prop :=
  (i ≤ 8 → i+1 ≤ k → (⟨⟨.light,i,0,false⟩,0,min 7 i⟩ : Job) ∈ jobs k) ∧
  (i ≤ 8 → i+2 ≤ k → (⟨⟨.two,i,0,false⟩,0,min 7 i⟩ : Job) ∈ jobs k) ∧
  (8 ≤ i → i+1 ≤ k →
    (⟨⟨.split,i,0,false⟩,7,i⟩ : Job) ∈ jobs k ∧
    ((i = 9 ∨ i = 10) →
      (⟨⟨.heavy,i,0,false⟩,7,(i:ℚ)-0.6⟩ : Job) ∈ jobs k ∧
      (⟨⟨.heavy,i,3,false⟩,(i:ℚ)-0.6,i⟩ : Job) ∈ jobs k ∧
      (⟨⟨.heavy,i,0,true⟩,7,i⟩ : Job) ∈ jobs k) ∧
    (i ≠ 9 → i ≠ 10 → (⟨⟨.heavy,i,0,false⟩,7,i⟩ : Job) ∈ jobs k))

set_option synthInstance.maxSize 8192
instance (k i : ℕ) : Decidable (RegularJobs k i) := by unfold RegularJobs; infer_instance

set_option maxHeartbeats 12000000 in
theorem job_table :
    groups.all (fun g => (List.range 12).all fun i => decide (2 ≤ i → RegularJobs g.1 i)) = true := by
  decide +kernel

theorem jobs_for {i : ℕ} (hg : (k,j) ∈ groups) (hl : 2 ≤ i) (hu : i ≤ 11) :
    RegularJobs k i := by
  have h := List.all_eq_true.mp job_table (k,j) hg
  have he : 2 ≤ i → RegularJobs k i := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))
  exact he hl

theorem Group.enough {i : ℕ} (g : Group k j n r a d) (hu : i ≤ 13) (hn : i ≤ n) :
    i ≤ k := by
  have := (bounds_group g.mem g.lo g.hi).2
  omega

theorem Group.low {i : ℕ} {mode : Mode} (g : Group k j n r a d) (hl : 2 ≤ i) (hu : i ≤ 8)
    (hc : mode = .light ∧ i+1 ≤ n ∨ mode = .two ∧ 3 ≤ i ∧ i+2 ≤ n)
    (hm : 0 ≤ m) (hm' : m ≤ 7) (hi : m ≤ i) :
    ∃ s, Verified ⟨mode,i,0,false⟩ n r m 0 s := by
  have hh := jobs_for g.mem hl (by omega)
  have ht : m ≤ (↑(min 7 (i:ℚ)) : ℝ) := by
    norm_cast
    simpa using (le_min hm' hi)
  have hz : 2*Depth.depth m ≤ 0 := by
    rw [Depth.depth,ite_eq_left (by linarith : m ≤ 9)]; norm_num
  refine g.run hl ?_ (by norm_num : (0:ℚ) ≤ 0) (by simpa using hm) ht hz (by simp) ?_
  · simp only
    rcases hc with ⟨rfl,_⟩|⟨rfl,h,_⟩ <;> simp_all
  · rcases hc with ⟨rfl,h⟩|⟨rfl,_,h⟩
    · exact hh.1 hu (g.enough (by omega) h)
    exact hh.2.1 hu (g.enough (by omega) h)

end Liu.Checks
end

/-! ## HeavySelection — Three heavy-weight branches including endpoints at k−0.6 -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Liu.Checks
open I Liu.Link Liu.Link.Layers Real
variable {x y z r s m a d : ℝ} {u v : I} {k n j N : ℕ}


variable {i : ℕ}
theorem Group.splitJob (g : Group k j n r a d) (hl : 8 ≤ i) (hu : i ≤ 11) (hc : i+1 ≤ n)
    (hm : 7 ≤ m) (hi : m ≤ i) (hz : 2*Depth.depth m ≤ z) :
    ∃ s, Verified ⟨.split,i,0,false⟩ n r m z s := by
  have h := (jobs_for g.mem (by omega) hu).2.2 hl (g.enough (by omega) hc)
  exact g.run (show 2 ≤ i by omega) (by simp) (by norm_num : (0:ℚ) ≤ 7)
    (by simpa using hm) (by simpa using hi) hz (by simp) h.1

theorem Group.heavyJob {C : Prop} (g : Group k j n r a d)
    (hl : 8 ≤ i) (hu : i ≤ 11) (hc : i+1 ≤ n) (hm : 7 ≤ m) (hi : m ≤ i)
    (hz : 2*Depth.depth m ≤ z) (h : 0.13 ≤ z ∨ C) :
    ∃ b intr s, (b = 0 ∨ b = 3 ∧ (i = 9 ∨ i = 10) ∧ i-0.6 ≤ m ∧ C) ∧
      Verified ⟨.heavy,i,b,intr⟩ n r m z s := by
  obtain ⟨_,h₁,h₂⟩ := (jobs_for g.mem (by omega) hu).2.2 hl (g.enough (by omega) hc)
  have he : 2 ≤ i := by omega
  have h₇ : (0:ℚ) ≤ 7 := by norm_num
  have h₇' : ((7:ℚ):ℝ) ≤ m := by simpa using hm
  have hi' : ((i:ℚ):ℝ) ≥ m := by simpa using hi
  by_cases hb : i = 9 ∨ i = 10
  · obtain ⟨ha,hb',hd⟩ := h₁ hb
    rcases h with hh|hh
    · obtain ⟨s,hs⟩ := g.run he (by simp) h₇ h₇' hi' hz (fun _ => hh) hd
      exact ⟨0,true,s,.inl rfl,hs⟩
    rcases le_total m ((i:ℝ)-0.6) with ht|ht
    · have hq : m ≤ (((i:ℚ)-0.6 : ℚ):ℝ) := by norm_num at ht ⊢; exact ht
      obtain ⟨s,hs⟩ := g.run he (by simp) h₇ h₇' hq hz (by simp) ha
      exact ⟨0,false,s,.inl rfl,hs⟩
    have hq : (((i:ℚ)-0.6 : ℚ):ℝ) ≤ m := by norm_num at ht ⊢; exact ht
    have hq' : 0 ≤ (i:ℚ)-0.6 := by
      have : (8:ℚ) ≤ i := by exact_mod_cast hl
      linarith
    obtain ⟨s,hs⟩ := g.run he (by simp) hq' hq hi' hz (by simp) hb'
    exact ⟨3,false,s,.inr ⟨rfl,hb,ht,hh⟩,hs⟩
  obtain ⟨s,hs⟩ := g.run he (by simp) h₇ h₇' hi' hz (by simp) (h₂ (by omega) (by omega))
  exact ⟨0,false,s,.inl rfl,hs⟩

end Liu.Checks
end
end
