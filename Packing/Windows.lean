module

public import Packing.Geometric
public import Oler.Polygon
public import Oler.HalfPacking

/-! # Boundary reserves from polygon estimates in Sections 4.3 and 6.1 -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Liu.Fold
open Oler Oler.Local Real Finset Oler.Edge

def charge (s : ℝ) := 1 - W s + 0.10*s

theorem comp_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2) :
    charge s ≤ charge t := by
  have ha : eta s ≤ eta t :=
    min_le_min le_rfl (div_le_div_of_nonneg_right
      (max_le_max le_rfl (by linarith)) (by norm_num))
  have hb : radius t ≤ radius s := by
    unfold radius
    linarith [sqrt_le_sqrt (show 1-t^2 ≤ 1-s^2 by nlinarith)]
  have hc : 0 ≤ radius t := by
    unfold radius
    linarith [le_sqrt_of_sq_le (show (1/2:ℝ)^2 ≤ 1-t^2 by nlinarith)]
  unfold charge W
  nlinarith [sq_le_sq₀ hc (hc.trans hb) |>.mpr hb]

theorem weight_zero : W 0 = 1 := by norm_num [W, radius, eta]

theorem charge_zero : charge 0 = 0 := by simp [charge, weight_zero]

theorem comp_nonneg {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/2) : 0 ≤ charge s :=
  charge_zero ▸ comp_mono le_rfl hs ht

theorem weight_bound {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/2) :
    1-W s ≤ 1.02*s := by
  have he : eta s ≤ 5*s := by
    by_cases h : s ≤ 391/1000
    · unfold eta
      rw [max_eq_left (by linarith)]
      exact (min_le_right _ _).trans (by linarith)
    exact (min_le_left _ _).trans (by linarith)
  unfold W radius
  nlinarith [sq_sqrt (show 0 ≤ 1-s^2 by nlinarith),sq_nonneg (1-√(1-s^2))]

/-- Normal coordinate after folding. -/
def fold (x : Space) : Space :=
  loc (|(Euclid.splitSpace x).1|, (Euclid.splitSpace x).2)

theorem reflect_count (w : HalfPacking) (g : Space → ℝ) :
    ∑ p ∈ w.Y, g (fold p) = 2*(∑ p ∈ w.X, g p) - ∑ p ∈ w.S, g (loc p) := by
  have h (p : Point) (hp : 0 ≤ p.1) : fold (loc p) = loc p := by
    simp [fold,loc,abs_of_nonneg hp]
  have hm (p : Point) (hp : 0 ≤ p.1) : fold (loc (mirror p)) = loc p := by
    simp [fold,loc,mirror,abs_of_nonneg hp]
  rw [w.expand, HalfPacking.X, sum_image loc_inj.injOn, sum_union w.distinct]
  have hs := sum_congr (s₁ := w.S) (s₂ := w.S) rfl
    (fun p hp => congrArg g (h p (w.slab p hp).1))
  have hg := sum_congr (s₁ := w.G) (s₂ := w.G) rfl
    (fun p hp => congrArg g (h p (by linarith [w.far p hp])))
  have hg' := sum_congr (s₁ := w.G) (s₂ := w.G) rfl
    (fun p hp => congrArg g (hm p (by linarith [w.far p hp])))
  rw [hs,hg,hg']
  ring

/-- Errors absorb grid points outside the good set. The term degreeLoss covers excess degree at bad sites. -/
structure Diagram (surface cost : ℝ) where
  I : Finset Space
  P : Finset Space
  good : Finset Space
  d : Space → ℝ
  m : Space → ℕ
  area : Space → ℝ
  err : Space → ℝ
  degreeLoss : ℝ
  range : ∀ p ∈ I, 0 ≤ d p ∧ d p ≤ 1/2
  aux : ∀ p ∈ I, p ∉ P → d p = 0
  degree : -degreeLoss ≤ ∑ p ∈ I, (6-(m p:ℝ))
  cover : ∑ p ∈ I, area p ≤ surface
  errors : 2/√3*((∑ p ∈ I, err p) + 0.0235*degreeLoss) ≤ cost
  polygon : ∀ p ∈ I, p ∈ good → 3 ≤ m p ∧ 0 ≤ err p ∧
    Polygon.B (m p) * radius (d p)^2 ≤ 4*(area p + err p)
  bad : ∀ p ∈ I, p ∉ good → 2 ≤ area p + err p

namespace Diagram
variable {s e : ℝ} (D : Diagram s e)

def base (p : Space) := √3/2 * W (D.d p) + 0.0235*(6-(D.m p:ℝ))

def excess (p : Space) := if p ∈ D.good then max 0 (D.area p - D.base p) else 0

def extra (p : Space) : ℝ := if p ∈ D.P then 0 else 1

def β (p : Space) := D.extra p + D.excess p + D.d p

def total := ∑ p ∈ D.I, D.β p

theorem beta_nn (p) (hp : p ∈ D.I) : 0 ≤ D.β p := by
  have h : 0 ≤ D.excess p := by unfold excess; split <;> simp
  have ha : 0 ≤ D.extra p := by unfold extra; split <;> norm_num
  exact add_nonneg (add_nonneg ha h) (D.range p hp).1

theorem total_nn : 0 ≤ D.total := sum_nonneg D.beta_nn

theorem area_comp (p) (hp : p ∈ D.I) :
    D.base p + D.excess p ≤ D.area p + D.err p := by
  obtain ⟨hl,hu⟩ := D.range p hp
  unfold excess
  split
  next hg =>
    obtain ⟨hm,he,h⟩ := D.polygon p hp hg
    rw [add_max]
    apply max_le
    · unfold base
      linarith [Polygon.eq45 hl hu hm]
    · linarith
  next hg =>
    have hw : W (D.d p) ≤ 1 := by
      have hr : radius (D.d p) ≤ 1 := by
        unfold radius
        linarith [sqrt_le_sqrt (show 1-D.d p^2 ≤ 1 by nlinarith),sqrt_one]
      have hl' : 0 ≤ radius (D.d p) := by
        unfold radius
        linarith [le_sqrt_of_sq_le (show (1/2:ℝ)^2 ≤ 1-D.d p^2 by nlinarith)]
      have he : 0 ≤ eta (D.d p) := by unfold eta; positivity
      unfold W
      nlinarith
    unfold base
    have hr : √3 ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith [D.bad p hp hg, Nat.cast_nonneg (α := ℝ) (D.m p),
      mul_le_mul_of_nonneg_left hw (sqrt_nonneg 3)]

theorem shadow :
    ∑ p ∈ D.I, (W (D.d p) + 2/√3 * D.excess p) ≤ 2/√3*s + e := by
  have h := sum_le_sum D.area_comp
  simp only [base,sum_add_distrib,← mul_sum] at h ⊢
  have hh : √3/2 * (∑ p ∈ D.I, W (D.d p)) + (∑ p ∈ D.I, D.excess p) ≤
      s + ((∑ p ∈ D.I, D.err p) + 0.0235*D.degreeLoss) := by
    linarith only [h,D.cover,D.degree]
  have ha := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2/√3 by positivity)
  rw [mul_add,← mul_assoc,show 2/√3*(√3/2) = (1:ℝ) by field_simp,one_mul,mul_add] at ha
  exact ha.trans (add_le_add le_rfl D.errors)
end Diagram
end Liu.Fold
