module

public import Packing.Series
public import Packing.Conclusion

/-! # Constants and 43 bisection steps of the scalar verifier over the reals -/
@[expose] public section
namespace Liu.Checks
open I
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 64000
set_option Elab.async false

theorem number (n : ℕ) : (ofN n).Contains n := ofN_sound n

theorem pi_mem : pi.Contains Real.pi := by
  have h := (number 4).mul (atan_sound one_mem (by norm_num) (by decide +kernel))
  rw [Real.arctan_one,Nat.cast_ofNat,show 4*(Real.pi/4) = Real.pi by ring] at h
  exact h

theorem rt2_mem : rt2.Contains B.rho := by
  simpa only [Nat.cast_ofNat] using! (number 2).root_sound (by decide +kernel)

theorem rt3_mem : rt3.Contains (Real.sqrt 3) := by
  simpa only [Nat.cast_ofNat] using! (number 3).root_sound (by decide +kernel)

theorem R_mem : R.Contains B.R := by
  simpa only [Nat.cast_ofNat] using! rt2_mem.div (number 2) (by decide)

theorem rStar_mem : rStar.Contains B.rStar :=
  one_mem.div ((pi_mem.mul rt2_mem).root_sound (by decide +kernel)) (by decide +kernel)

theorem omega_mem : omega0.Contains B.omega0 := by
  have hz : (1/3:I).Contains (1/3 : ℝ) := by
    simpa only [Nat.cast_ofNat] using! one_mem.div (number 3) (by decide)
  have h := acos_sound hz (by norm_num) (by norm_num) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using! ((number 3).mul h).sub pi_mem

theorem b_mem : b.Contains B.b := by
  have h₁ := ((number 6).mul omega_mem).sub pi_mem
  have h₂ := (number 3).mul (((number 4).mul pi_mem).sub ((number 20).mul omega_mem))
  simpa only [Nat.cast_ofNat] using! h₁.div h₂ (by decide +kernel)

theorem theta_mem : theta.Contains (34*Real.pi/180) := by
  simpa only [Nat.cast_ofNat] using! ((number 34).mul pi_mem).div (number 180) (by decide)

theorem t_mem : t.Contains (Real.cos (34*Real.pi/180)) :=
  cosine_sound theta_mem (by decide +kernel)

theorem q_mem : q.Contains (Real.sin (34*Real.pi/180)) := by
  let z := 34*Real.pi/180
  have h := (one_mem.sub (t_mem.mul t_mem)).root_sound (by decide +kernel)
  have hz : 0 ≤ Real.sin z := Real.sin_nonneg_of_nonneg_of_le_pi (by unfold z; positivity)
    (by unfold z; linarith [Real.pi_pos])
  have he : 1-Real.cos z*Real.cos z = Real.sin z^2 := by
    linarith [Real.sin_sq_add_cos_sq z]
  rw [he,Real.sqrt_sq hz] at h
  exact h

theorem test_mem {n : ℕ} (hn : 1 ≤ n) (x : ℚ) :
    (radTest n x).Contains (B.rho*B.chain n x-(n : ℝ)) := by
  have h := (((rt2_mem.mul pi_mem).mul ((ofQ_sound x).pow 2)).mul
      ((number (n-1)).add (((number 4).mul (ofQ_sound x)).div (number 3) (by decide)))).sub (number n)
  rw [Nat.cast_sub hn,Nat.cast_one,Nat.cast_ofNat,Nat.cast_ofNat] at h
  convert h using 1
  · rfl
  unfold B.chain
  ring

/-- The two endpoint signs suffice regardless of how bisection selected the endpoints. -/
theorem bracket {n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : B.Threshold n r)
    {l h : ℚ} (_hl : 0 ≤ l)
    (left : gt 0 (radTest n l) = true) (right : gt (radTest n h) 0 = true) (hh : 0 ≤ h) :
    (hull (ofQ l) (ofQ h)).Contains r := by
  have h₁ := gt_sound zero_mem (test_mem hn l) left
  have h₂ := gt_sound (test_mem hn h) zero_mem right
  have h0 : (0:ℝ) ≤ h := by exact_mod_cast hh
  have lr : (l:ℝ) ≤ r := by
    by_contra! bad
    linarith [B.chain_strict hn hr.1.le bad,hr.2]
  have rh : r ≤ (h:ℝ) := by
    by_contra! bad
    linarith [B.chain_strict hn h0 bad,hr.2]
  exact ⟨(ofQ_sound l).1.trans (mul_le_mul_of_nonneg_right lr scale_pos.le),
    (mul_le_mul_of_nonneg_right rh scale_pos.le).trans (ofQ_sound h).2⟩

def radiusOK (n : ℕ) : Bool :=
  n == 0 || (decide (0 ≤ (endpoints n).1 ∧ 0 ≤ (endpoints n).2) && (radius n).valid)

theorem all_endpoints :
    groups.all (fun g => radiusOK g.1 && radiusOK g.2) = true := by decide +kernel

theorem radius_mem {n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : B.Threshold n r) (ok : radiusOK n = true) :
    (radius n).Contains r := by
  have hne : (n == 0) = false := by simp [show n ≠ 0 by omega]
  unfold radiusOK at ok
  rw [hne,Bool.false_or] at ok
  obtain ⟨hlh,hv⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hl,hh⟩ := of_decide_eq_true hlh
  rw [radius,hne] at hv ⊢
  have sides : gt 0 (radTest n (endpoints n).1) && gt (radTest n (endpoints n).2) 0 :=
    (Bool.and_eq_true_iff.mp hv).2
  have ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp sides
  exact bracket hn hr hl h₁ h₂ hh

theorem group_radii {n last : ℕ} (hg : (n,last) ∈ groups) :
    (∀ r, B.Threshold n r → (radius n).Contains r) ∧
    (if last = 0 then (radius last).Contains B.rStar
     else ∀ r, B.Threshold last r → (radius last).Contains r) := by
  have ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_endpoints (n,last) hg)
  have first : groups.all (fun g => decide (1 ≤ g.1)) = true := by decide
  have hn : 1 ≤ n := of_decide_eq_true (List.all_eq_true.mp first (n,last) hg)
  refine ⟨fun _ hr => radius_mem hn hr ha,?_⟩
  split
  next h => subst last; exact rStar_mem
  next h => exact fun _ hr => radius_mem (by omega) hr hb


/-- The positive root in (7.1) is nonincreasing in the number of sites. -/
theorem radius_antitone {k n : ℕ} {r a : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ha : B.Threshold k a) (hr : B.Threshold n r) : r ≤ a := by
  have hs := B.threshold_above_star hk ha
  have hp : 0 < B.rStar := by linarith [B.rStar_bounds.1]
  have hmul : 1 < B.rho*Real.pi*a^2 := by
    rw [← B.critical_scale]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs hp.le (by decide))
      (mul_pos B.rho_pos Real.pi_pos)
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  by_contra! bad
  have hlt := B.chain_strict (hk.trans hkn) ha.1.le bad
  have he := hr.2
  have hf := ha.2
  unfold B.chain at he hf hlt
  linarith [mul_nonneg (sub_nonneg.mpr hkn') (sub_nonneg.mpr hmul.le)]

theorem groups_cover {m : ℕ} (hm : 4 ≤ m) :
    ∃ k n, (k,n) ∈ groups ∧ k ≤ m ∧ (n = 0 ∨ m ≤ n) := by
  by_cases h : m < 1000
  · have table : (List.range' 4 996).all (fun i =>
        groups.any fun g => decide (g.1 ≤ i ∧ (g.2 = 0 ∨ i ≤ g.2))) = true := by decide +kernel
    have mem : m ∈ List.range' 4 996 := List.mem_range'.mpr ⟨m-4,by omega,by omega⟩
    obtain ⟨⟨k,n⟩,hg,hg'⟩ := List.any_eq_true.mp (List.all_eq_true.mp table m mem)
    exact ⟨k,n,hg,of_decide_eq_true hg'⟩
  · exact ⟨1000,0,by decide,by omega,Or.inl rfl⟩

/-- The 24 groups cover all positive roots for m ≥ 4. The final group uses the limiting radius as its lower endpoint. -/
theorem all_radii_enclosed {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : B.Threshold m r) :
    ∃ k n, (k,n) ∈ groups ∧ k ≤ m ∧ (n = 0 ∨ m ≤ n) ∧
      (hull (radius n) (radius k)).Contains r := by
  obtain ⟨k,n,hg,hk,hn⟩ := groups_cover hm
  have first : groups.all (fun g => decide (1 ≤ g.1)) = true := by decide
  have hk' : 1 ≤ k := of_decide_eq_true (List.all_eq_true.mp first (k,n) hg)
  have hm' : 1 ≤ m := by omega
  obtain ⟨ha,hb⟩ := group_radii hg
  obtain ⟨a,hat,_⟩ := B.threshold_unique hk'
  refine ⟨k,n,hg,hk,hn,?_,?_⟩
  · change ((radius n).lo : ℝ) ≤ r*D
    split at hb
    next h =>
      exact hb.1.trans (mul_le_mul_of_nonneg_right
        (B.threshold_above_star hm' hr).le scale_pos.le)
    next h =>
      have hmn : m ≤ n := by omega
      obtain ⟨z,hz,_⟩ := B.threshold_unique (hm'.trans hmn)
      exact (hb z hz).1.trans
        (mul_le_mul_of_nonneg_right (radius_antitone hm' hmn hr hz) scale_pos.le)
  · exact (mul_le_mul_of_nonneg_right (radius_antitone hk' hk hat hr) scale_pos.le).trans
      (ha a hat).2

end Liu.Checks
