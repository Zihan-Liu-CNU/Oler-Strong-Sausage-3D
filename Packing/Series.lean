module

public import Packing.Checks
public import Packing.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

@[expose] public section

/-!
## Enclosure — Real semantics of fixed-point enclosures

Contains records endpoint bounds. Division needs a positive lower endpoint for the denominator. The
root lemmas require the corresponding validity check.
-/
namespace Liu.Checks.I
open Real
set_option autoImplicit false

def Contains (u : I) (x : ℝ) : Prop := (u.lo : ℝ) ≤ x*D ∧ x*D ≤ (u.hi : ℝ)

theorem scale_pos : (0 : ℝ) < D := by norm_num [D]

theorem gt_sound {u v : I} {x y : ℝ} (hu : u.Contains x) (hv : v.Contains y)
    (h : gt u v = true) : y < x := by
  have ht : v.hi < u.lo := by simpa [gt] using (Bool.and_eq_true_iff.mp h).2
  apply (mul_lt_mul_iff_left₀ scale_pos).mp
  exact hv.2.trans_lt ((show (v.hi : ℝ) < u.lo by exact_mod_cast ht).trans_le hu.1)

theorem ofN_sound (n : ℕ) : (ofN n).Contains n := by
  simp [Contains,ofN,make,mul_comm]

theorem down (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ)*b ≤ (a : ℝ) := by
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem up (a b : ℤ) (hb : 0 < b) : (a : ℝ) ≤ ((-((-a) / b) : ℤ) : ℝ)*b := by
  have h := down (-a) b hb
  rw [Int.cast_neg] at h ⊢
  linarith

theorem ofQ_sound (q : ℚ) : (ofQ q).Contains (q : ℝ) := by
  have hd : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  have hp : (0 : ℝ) < (q.den : ℤ) := by exact_mod_cast hd
  have h : (q : ℝ)*D*(q.den : ℤ) = ((q.num*D : ℤ) : ℝ) := by
    rw [Rat.cast_def,Int.cast_mul,Int.cast_natCast]
    have hq : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    field_simp
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [h]
    exact down _ _ hd
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [h]
    exact up _ _ hd

variable {u v : I} {x y : ℝ}

theorem Contains.add (hu : u.Contains x) (hv : v.Contains y) : (u+v).Contains (x+y) := by
  change ((u.lo+v.lo : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((u.hi+v.hi : ℤ) : ℝ)
  rw [Int.cast_add,Int.cast_add,add_mul]
  exact ⟨add_le_add hu.1 hv.1,add_le_add hu.2 hv.2⟩

theorem Contains.neg (hu : u.Contains x) : (-u).Contains (-x) := by
  change ((-u.hi : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((-u.lo : ℤ) : ℝ)
  rw [Int.cast_neg,Int.cast_neg,neg_mul]
  exact ⟨neg_le_neg hu.2,neg_le_neg hu.1⟩

theorem Contains.sub (hu : u.Contains x) (hv : v.Contains y) : (u-v).Contains (x-y) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

private theorem between {a b z t L H : ℝ}
    (h : a ≤ z ∧ z ≤ b) (ha : L ≤ a*t ∧ a*t ≤ H) (hb : L ≤ b*t ∧ b*t ≤ H) :
    L ≤ z*t ∧ z*t ≤ H := by
  rcases le_total 0 t with hp|hn
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right h.1 hp),
      (mul_le_mul_of_nonneg_right h.2 hp).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right h.2 hn),
      (mul_le_mul_of_nonpos_right h.1 hn).trans ha.2⟩

private theorem four_corners {a b c d X Y : ℝ} (hx : a ≤ X ∧ X ≤ b) (hy : c ≤ Y ∧ Y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ X*Y ∧
      X*Y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  apply between hx
  · rw [mul_comm a Y]
    apply between hy <;> rw [mul_comm _ a] <;> simp only [min_le_iff,le_max_iff] <;> grind
  · rw [mul_comm b Y]
    apply between hy <;> rw [mul_comm _ b] <;> simp only [min_le_iff,le_max_iff] <;> grind

theorem Contains.mul (hu : u.Contains x) (hv : v.Contains y) : (u*v).Contains (x*y) := by
  let l := min (min (u.lo*v.lo) (u.lo*v.hi)) (min (u.hi*v.lo) (u.hi*v.hi))
  let h := max (max (u.lo*v.lo) (u.lo*v.hi)) (max (u.hi*v.lo) (u.hi*v.hi))
  have hc : (l : ℝ) ≤ (x*D)*(y*D) ∧ (x*D)*(y*D) ≤ (h : ℝ) := by
    simp only [l,h,Int.cast_min,Int.cast_max,Int.cast_mul]
    exact four_corners hu hv
  have hD : (0 : ℤ) < D := by decide
  have eqn : x*y*D*D = (x*D)*(y*D) := by ring
  constructor
  · apply (mul_le_mul_iff_left₀ scale_pos).mp
    rw [eqn]
    exact (down l D hD).trans hc.1
  · apply (mul_le_mul_iff_left₀ scale_pos).mp
    rw [eqn]
    exact hc.2.trans (up h D hD)

theorem Contains.inv (hu : u.Contains x) (hp : 0 < u.lo) :
    (invPos u).Contains (1/x) := by
  have hlo : (0 : ℝ) < u.lo := by exact_mod_cast hp
  have hx := hlo.trans_le hu.1
  have hhi : (0 : ℝ) < u.hi := hx.trans_le hu.2
  have hh : 0 < u.hi := by exact_mod_cast hhi
  have hD := scale_pos
  have x0 : 0 < x := pos_of_mul_pos_left hx hD.le
  have eqn : 1/x*D*(x*D) = ((D*D : ℤ) : ℝ) := by
    rw [Int.cast_mul]
    field_simp
  constructor
  · apply (mul_le_mul_iff_left₀ hhi).mp
    exact (down (D*D) u.hi hh).trans (eqn.ge.trans
      (mul_le_mul_of_nonneg_left hu.2 (by positivity)))
  · apply (mul_le_mul_iff_left₀ hlo).mp
    exact (mul_le_mul_of_nonneg_left hu.1 (show 0 ≤ 1/x*D by positivity)).trans
      (eqn.le.trans (up (D*D) u.lo hp))

theorem Contains.div (hu : u.Contains x) (hv : v.Contains y) (hp : 0 < v.lo) :
    (u/v).Contains (x/y) := by
  rw [show x/y = x*(1/y) by ring]
  exact hu.mul (hv.inv hp)

theorem Contains.pow (hu : u.Contains x) (n : ℕ) : (u^n).Contains (x^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    change (ofN 1).Contains 1
    simpa using ofN_sound 1
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hu

theorem Contains.mn (hu : u.Contains x) (hv : v.Contains y) : (mn u v).Contains (min x y) := by
  change ((min u.lo v.lo : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((min u.hi v.hi : ℤ) : ℝ)
  rw [Int.cast_min,Int.cast_min,min_mul_of_nonneg _ _ scale_pos.le]
  exact ⟨min_le_min hu.1 hv.1,min_le_min hu.2 hv.2⟩

theorem Contains.mx (hu : u.Contains x) (hv : v.Contains y) : (mx u v).Contains (max x y) := by
  change ((max u.lo v.lo : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((max u.hi v.hi : ℤ) : ℝ)
  rw [Int.cast_max,Int.cast_max,max_mul_of_nonneg _ _ scale_pos.le]
  exact ⟨max_le_max hu.1 hv.1,max_le_max hu.2 hv.2⟩

theorem Contains.root_sound (hu : u.Contains x) (ok : (root u).valid = true) :
    (root u).Contains (√x) := by
  have cert : 0 ≤ u.lo * D ∧ (root u).lo^2 ≤ u.lo*D ∧ u.hi*D < (root u).hi^2 := by
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have hd := scale_pos
  have hx : 0 ≤ x := by
    have h : (0 : ℝ) ≤ (u.lo : ℝ)*D := by exact_mod_cast cert.1
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right hu.1 hd.le)) hd) hd
  have he : (√x*D)^2 = x*D*D := by rw [mul_pow,sq_sqrt hx]; ring
  have hl : ((root u).lo : ℝ)^2 ≤ (u.lo : ℝ)*D := by exact_mod_cast cert.2.1
  have hh : (u.hi : ℝ)*D < ((root u).hi : ℝ)^2 := by exact_mod_cast cert.2.2
  have l0 : (0 : ℝ) ≤ (root u).lo := by simp [root,make]
  have h0 : (0 : ℝ) ≤ (root u).hi := by simp [root,make]; positivity
  constructor
  · apply (pow_le_pow_iff_left₀ l0 (by positivity) (by decide : 2 ≠ 0)).mp
    rw [he]
    exact hl.trans (mul_le_mul_of_nonneg_right hu.1 hd.le)
  · apply (pow_le_pow_iff_left₀ (by positivity) h0 (by decide : 2 ≠ 0)).mp
    rw [he]
    exact (mul_le_mul_of_nonneg_right hu.2 hd.le).trans hh.le

theorem Contains.cube (hu : u.Contains x) (ok : (cb u).valid = true)
    {z : ℝ} (hz : 0 ≤ z) (he : z^3 = x) : (cb u).Contains z := by
  have cert : 0 ≤ u.lo*D*D ∧ (cb u).lo^3 ≤ u.lo*D*D ∧ u.hi*D*D < (cb u).hi^3 := by
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have hd := scale_pos
  have hid : (z*D)^3 = x*D*D*D := by rw [mul_pow,he]; ring
  have hl : ((cb u).lo : ℝ)^3 ≤ (u.lo : ℝ)*D*D := by exact_mod_cast cert.2.1
  have hh : (u.hi : ℝ)*D*D < ((cb u).hi : ℝ)^3 := by exact_mod_cast cert.2.2
  have l0 : (0 : ℝ) ≤ (cb u).lo := by simp [cb,make]
  have h0 : (0 : ℝ) ≤ (cb u).hi := by simp [cb,make]; positivity
  constructor
  · apply (pow_le_pow_iff_left₀ l0 (by positivity) (by decide : 3 ≠ 0)).mp
    rw [hid]
    exact hl.trans (by gcongr; exact hu.1)
  · apply (pow_le_pow_iff_left₀ (by positivity) h0 (by decide : 3 ≠ 0)).mp
    rw [hid]
    exact le_trans (by gcongr; exact hu.2) hh.le

end Liu.Checks.I

/-!
## Series — Arctangent, arccosine and cosine enclosures

The Horner loop, half-angle reductions and truncation errors are related to Mathlib's real
functions.
-/
namespace Liu.Checks.I
open Real Finset
set_option autoImplicit false
variable {u v : I} {x y : ℝ}

theorem one_mem : (1 : I).Contains 1 := by simpa using! ofN_sound 1
theorem zero_mem : (0 : I).Contains 0 := by simpa using! ofN_sound 0

theorem positive_literal {n : ℕ} (h : 0 < n) : 0 < (ofN n).lo := by
  change 0 < D * (n : ℤ)
  exact mul_pos (by decide) (by exact_mod_cast h)

theorem valid_mul (h : (u*v).valid = true) : u.valid = true ∧ v.valid = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

theorem valid_div (h : (u/v).valid = true) :
    u.valid = true ∧ v.valid = true ∧ 0 < v.lo := by
  obtain ⟨h₁,h₂⟩ := valid_mul (v := invPos v) h
  exact ⟨h₁,by simpa [invPos,make] using (Bool.and_eq_true_iff.mp h₂).1⟩

theorem valid_add (h : (u+v).valid = true) : u.valid = true ∧ v.valid = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

/-! ## Alternating series for the arctangent -/

noncomputable def partialAt (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (-1:ℝ)^i * (x^(2*i+1)/((2*i+1 : ℕ) : ℝ))

theorem atan_error (hx : 0 ≤ x) (hx' : x ≤ 1/5) :
    0 ≤ arctan x - partialAt x 16 ∧ arctan x - partialAt x 16 ≤ (1/5:ℝ)^33 := by
  let f (i : ℕ) := x^(2*i+1) / ((2*i+1 : ℕ) : ℝ)
  have anti : Antitone f := by
    intro i j hij
    unfold f
    apply div_le_div₀ (by positivity) _ (by positivity) (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega))
    exact pow_le_pow_of_le_one hx (by linarith) (by omega)
  have ht := (hasSum_arctan (show ‖x‖ < 1 by rw [norm_eq_abs,abs_of_nonneg hx]; linarith)).tendsto_sum_nat
  simp only [mul_div_assoc] at ht
  have hl := anti.alternating_series_le_tendsto ht 8
  have hh := anti.tendsto_le_alternating_series ht 8
  change partialAt x 16 ≤ arctan x at hl
  change arctan x ≤ partialAt x (16+1) at hh
  have hstep : partialAt x (16+1) = partialAt x 16 + x^33/33 := by
    unfold partialAt
    rw [sum_range_succ]
    norm_num
  rw [hstep] at hh
  have hp := pow_le_pow_left₀ hx hx' 33
  exact ⟨sub_nonneg.mpr hl,by linarith [show 0 ≤ x^33 by positivity]⟩

def horner (z : I) (n : ℕ) (v : I) : I :=
  (List.range n).reverse.foldl (fun w j => w*z + 1/ofN (2*j+1)) v

theorem horner_sound (hu : u.Contains x) (n : ℕ) (hv : v.Contains y) :
    (horner u n v).Contains (y*x^n + ∑ j ∈ range n, x^j / ((2*j+1 : ℕ) : ℝ)) := by
  induction n generalizing v y with
  | zero => simpa [horner]
  | succ n ih =>
    have h := ih ((hv.mul hu).add (one_mem.div (ofN_sound (2*n+1)) (positive_literal (by omega))))
    rw [show horner u (n+1) v = horner u n (v*u+1/ofN (2*n+1)) by
      simp [horner,List.range_succ]]
    rw [sum_range_succ]
    convert h using 1
    ring

def tiny (t : I) : I :=
  let e := (D+5^33-1)/5^33
  horner (-(t*t)) 16 0 * t +
    make (-e) e (decide (max t.lo.natAbs t.hi.natAbs * 5 ≤ D.toNat))

theorem tiny_sound (hu : u.Contains x) (hx : 0 ≤ x) (ok : (tiny u).valid = true) :
    (tiny u).Contains (arctan x) := by
  let e := (D+5^33-1)/5^33
  let err := make (-e) e (decide (max u.lo.natAbs u.hi.natAbs * 5 ≤ D.toNat))
  have he : err.valid = true := (valid_add (u := horner (-(u*u)) 16 0*u) (v := err) ok).2
  have hlim : max u.lo.natAbs u.hi.natAbs * 5 ≤ D.toNat :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp he).1
  have hhi : u.hi * 5 ≤ D := by
    have hnat : u.hi.natAbs * 5 ≤ D.toNat := (Nat.mul_le_mul_right 5 (le_max_right _ _)).trans hlim
    have hcast : (u.hi.natAbs : ℤ)*5 ≤ (D.toNat : ℤ) := by exact_mod_cast hnat
    rw [Int.toNat_of_nonneg (by decide : 0 ≤ D)] at hcast
    exact (mul_le_mul_of_nonneg_right Int.le_natAbs (by norm_num : (0:ℤ) ≤ 5)).trans hcast
  have hx' : x ≤ 1/5 := by
    have hhir : (u.hi : ℝ)*5 ≤ D := by exact_mod_cast hhi
    apply (mul_le_mul_iff_left₀ scale_pos).mp
    linarith [hu.2]
  obtain ⟨hl,hh⟩ := atan_error hx hx'
  have her : err.Contains (arctan x - partialAt x 16) := by
    constructor
    · exact le_trans (by norm_num [err,make,e,D]) (mul_nonneg hl scale_pos.le)
    · exact (mul_le_mul_of_nonneg_right hh scale_pos.le).trans (by norm_num [err,make,e,D])
  have hv : (horner (-(u*u)) 16 0 * u).Contains (partialAt x 16) := by
    have h := (horner_sound (hu.mul hu).neg 16 zero_mem).mul hu
    rw [zero_mul,zero_add,Finset.sum_mul] at h
    convert h using 1
    unfold partialAt
    apply sum_congr rfl
    intro i _
    rw [pow_succ,pow_mul,neg_pow]
    ring
  have h := hv.add her
  rw [add_sub_cancel] at h
  exact h

def halfStep (t : I) : I := t/(1+root (1+t*t))
noncomputable def halfArg (x : ℝ) := x/(1+√(1+x*x))

theorem half_identity (hx : 0 ≤ x) : 2*arctan (halfArg x) = arctan x := by
  have hp : 0 < 1+√(1+x*x) := by positivity
  have hsq := sq_sqrt (show 0 ≤ 1+x*x by positivity)
  have hx' : x < √(1+x*x) := (lt_sqrt hx).2 (by nlinarith)
  have ha : 0 ≤ halfArg x := div_nonneg hx hp.le
  have hb : halfArg x < 1 := (div_lt_iff₀ hp).2 (by linarith)
  rw [two_mul_arctan (by linarith : -1 < halfArg x) hb]
  congr 1
  apply (div_eq_iff (show 1-(halfArg x)^2 ≠ 0 by nlinarith)).2
  unfold halfArg
  field_simp
  rw [← sq x] at hsq
  linarith [congrArg (fun z => x*z) hsq]

theorem half_sound (hu : u.Contains x) (ok : (halfStep u).valid = true) :
    u.valid = true ∧ (halfStep u).Contains (halfArg x) := by
  have ⟨h₁,h₂,h₃⟩ := valid_div (u := u) (v := 1+root (1+u*u)) ok
  have h := (valid_add (u := 1) (v := root (1+u*u)) h₂).2
  exact ⟨h₁,hu.div (one_mem.add ((one_mem.add (hu.mul hu)).root_sound h)) h₃⟩

theorem atan_sound (hu : u.Contains x) (hx : 0 ≤ x) (ok : (atan u).valid = true) :
    (atan u).Contains (arctan x) := by
  change ((8:I)*tiny (halfStep (halfStep (halfStep u)))).valid = true at ok
  have ht := (valid_mul ok).2
  have h₃ := (valid_mul (valid_add (u := horner _ 16 0 * halfStep (halfStep (halfStep u)))
    (v := make _ _ _) ht).1).2
  have h₂ := (valid_div (u := halfStep (halfStep u)) (v := 1+root (1+halfStep (halfStep u)*halfStep (halfStep u))) h₃).1
  have h₁ := (valid_div (u := halfStep u) (v := 1+root (1+halfStep u*halfStep u)) h₂).1
  have hs := (half_sound (half_sound (half_sound hu h₁).2 h₂).2 h₃).2
  have ha : 0 ≤ halfArg x := by unfold halfArg; positivity
  have hb : 0 ≤ halfArg (halfArg x) := div_nonneg ha (by positivity)
  have hc : 0 ≤ halfArg (halfArg (halfArg x)) := div_nonneg hb (by positivity)
  have eqn : arctan x = 8*arctan (halfArg (halfArg (halfArg x))) := by
    linarith [half_identity hx,half_identity ha,half_identity hb]
  rw [eqn]
  simpa only [Nat.cast_ofNat] using! (ofN_sound 8).mul (tiny_sound hs hc ht)


/-! ## Half-angle identity for the arccosine -/

theorem acos_sound (hu : u.Contains x) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ok : (acos u).valid = true) : (acos u).Contains (arccos x) := by
  let z := √((1-x)/(1+x))
  let v := root ((1-u)/(1+u))
  have hθ := (valid_mul (u := 2) (v := atan v) ok).2
  have hv : v.valid = true := by
    have ht := (valid_mul (u := 8) (v := tiny (halfStep (halfStep (halfStep v)))) hθ).2
    have hh := (valid_mul (valid_add (u := horner _ 16 0 * halfStep (halfStep (halfStep v)))
      (v := make _ _ _) ht).1).2
    have step {a : I} (h : (halfStep a).valid = true) : a.valid = true :=
      (valid_div (u := a) (v := 1+root (1+a*a)) h).1
    exact step (step (step hh))
  have hdiv : ((1-u)/(1+u)).valid = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).1
  have hd := (valid_div (u := 1-u) (v := 1+u) hdiv).2.2
  have hmem : v.Contains z :=
    (((one_mem.sub hu).div (one_mem.add hu) hd).root_sound hv)
  have hz : 0 ≤ z := sqrt_nonneg _
  have hsq : z^2 = (1-x)/(1+x) := sq_sqrt (div_nonneg (by linarith) (by positivity))
  have he : cos (2*arctan z) = x := by
    rw [cos_two_mul,cos_sq_arctan,hsq]
    have hp : 0 < 1+(1-x)/(1+x) := by rw [← hsq]; positivity
    rw [sub_eq_iff_eq_add, ← mul_div_assoc, div_eq_iff hp.ne']
    field_simp
    ring
  have iden : arccos x = 2*arctan z :=
    arccos_eq_of_eq_cos (by have := arctan_nonneg.mpr hz; positivity)
      (by linarith [arctan_lt_pi_div_two z]) he.symm
  rw [iden]
  simpa only [Nat.cast_ofNat] using! (ofN_sound 2).mul (atan_sound hmem hz hθ)

/-! ## Cosine polynomial and one-sided truncation error -/

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact,ih,Nat.factorial_succ]

def cosLoop (t : I) (n : ℕ) : I :=
  (List.range n).foldl (fun v i =>
    let a := t^(2*i) / ofN (fact (2*i))
    if i%2 == 0 then v+a else v-a) (0 : I)

noncomputable def partialCos (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (-1:ℝ)^i*x^(2*i)/((2*i).factorial : ℝ)

theorem cosLoop_sound (hu : u.Contains x) (n : ℕ) :
    (cosLoop u n).Contains (partialCos x n) := by
  induction n with
  | zero =>
    rw [partialCos,sum_range_zero]
    exact zero_mem
  | succ n ih =>
    rw [show cosLoop u (n+1) =
        (if n%2 == 0 then cosLoop u n + u^(2*n)/ofN (fact (2*n))
         else cosLoop u n - u^(2*n)/ofN (fact (2*n))) by
        simp [cosLoop,List.range_succ]]
    rw [fact_eq,partialCos,sum_range_succ]
    have h := (hu.pow (2*n)).div (ofN_sound (2*n).factorial) (positive_literal (Nat.factorial_pos _))
    by_cases he : Even n
    · have hmod := Nat.even_iff.mp he
      rw [hmod, he.neg_one_pow,one_mul]
      exact ih.add h
    · have ho := Nat.not_even_iff_odd.mp he
      have hmod := Nat.odd_iff.mp ho
      rw [hmod,ho.neg_one_pow,neg_one_mul,neg_div,← sub_eq_add_neg]
      exact ih.sub h

theorem cosine_error (hx : 0 < x) (hx' : x < 1) :
    -(1/((22 : ℕ).factorial : ℝ)) ≤ cos x - partialCos x 11 ∧
      cos x - partialCos x 11 ≤ 0 := by
  have hl : partialCos x (11+1) < cos x := sum_lt_cos hx.ne' ⟨6,rfl⟩ (by decide)
  have hh : cos x ≤ partialCos x 11 := cos_le_sum x ⟨5,rfl⟩
  have step : partialCos x (11+1) = partialCos x 11 - x^22/((22 : ℕ).factorial : ℝ) := by
    unfold partialCos
    rw [sum_range_succ]
    norm_num [sub_eq_add_neg,neg_div]
  rw [step] at hl
  have hb := div_le_div_of_nonneg_right (pow_le_one₀ hx.le hx'.le (n := 22))
      (Nat.cast_nonneg (α := ℝ) (22 : ℕ).factorial)
  exact ⟨by linarith,sub_nonpos.mpr hh⟩

theorem cosine_sound (hu : u.Contains x) (ok : (cosine u).valid = true) :
    (cosine u).Contains (cos x) := by
  let a := ofQ (1 / (fact 22 : ℚ))
  let err := make (-a.hi) 0 (gt u 0 && gt 1 u)
  have h := (valid_add (u := cosLoop u 11) (v := err) ok).2
  have ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  obtain ⟨hl,hh⟩ := cosine_error (gt_sound hu zero_mem h₁) (gt_sound one_mem hu h₂)
  have he : (1/((22 : ℕ).factorial : ℝ))*D ≤ (a.hi : ℝ) := by
    have hq := (ofQ_sound (1 / (fact 22 : ℚ))).2
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,fact_eq] at hq
    unfold a
    rw [fact_eq]
    exact hq
  have hrem : err.Contains (cos x-partialCos x 11) := by
    constructor
    · change ((-a.hi : ℤ) : ℝ) ≤ _
      rw [Int.cast_neg]
      linarith [mul_le_mul_of_nonneg_right hl scale_pos.le]
    · change _ ≤ ((0 : ℤ) : ℝ)
      rw [Int.cast_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hh scale_pos.le
  have hc := (cosLoop_sound hu 11).add hrem
  rw [add_sub_cancel] at hc
  exact hc

end Liu.Checks.I
