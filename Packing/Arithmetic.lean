module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# Scalar estimates and error absorption for Theorem A

Decimal literals denote exact rational values. The statements below are proved over the reals.
-/
@[expose] public section

namespace Liu.A
set_option autoImplicit false
open Real

theorem angle_bounds :
    let d : ℝ := 1.26
    let z2 := d^2 - d^4/3
    let u := 2*d^2 - 0.997
    1-d^2/3 > (2/3 : ℝ)^2 ∧ -(1/3 : ℝ) < 1-2/3*d^2 ∧
    (1-2/3 : ℝ) = 1/3 ∧ 0 < u ∧ u^2 < 4*d^2*z2 ∧
    3*(3 : ℝ)^2 > 9*1.56^2 ∧ d^4/3+0.26^2/4 < 1 ∧
    (2*(2/3)-1/3 : ℝ) = 1 ∧ (4*(2/3) : ℝ) > 2 ∧ 2 > d^2 ∧
    (17/4 : ℝ) > 0.26^2 := by norm_num

theorem chamber_margins :
    let δ : ℝ := 1/1000
    (1+δ)^2/3 < 1/2 ∧ (1+δ)^2 < 2 ∧ 1+2*δ < 1.231 ∧
    (1.3254+2*δ)^2 < 2 ∧ (1+δ)^2 < 2^2 ∧ 2 < (2-2*δ)^2 ∧
    (3/4 : ℝ) > 0.85^2 ∧ (1+1.26 : ℝ) < 3 ∧ 3+2 = 5 ∧
    25*3 < 9^2 ∧ 3*16^2*4 < 100^2 ∧ (7/4 : ℝ)^2 > 3 ∧
    (7/4+1/100 : ℝ) < 3 := by norm_num

theorem matching_buffers {a : ℝ} (ha : 10 ≤ a) :
    let H := 10*a+20
    2*H+10+a+10 < 4*H-1 ∧ 4*H+2*(H+2) < 8*H := by
  dsimp
  constructor <;> linarith

theorem reserves :
    (0.02*0.391 : ℝ) > 0.004 ∧ (1.02+0.10 : ℝ) = 1.12 ∧
    (1-0.96*1.12/2 : ℝ) > 0 ∧ (0.96*(8*9)/(0.96-0.95) : ℝ) = 6912 ∧
    (0.095-0.05*1.02 : ℝ) = 0.044 ∧ (1-0.96 : ℝ) = 0.04 ∧
    (0.04-0.02 : ℝ) = 0.02 := by norm_num

/-- The tetrahedral counting identity holds for every parameter. -/
theorem tetrahedron (m : ℝ) :
    (m+3)*(m+2)*(m+1)/6 = m^3/6+m^2+11*m/6+1 := by ring

/-- A nonnegative polynomial decomposition proves the second inequality in (5.1) in two variables. -/
theorem angle_ratio {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x+y ≤ 0.26) :
    ((1+x)^4+(1+y)^4-3+3/4*(x-y)^2)/(2*(1+x)^2*(1+y)^2) ≤ -1/2+3*(x+y) := by
  rw [div_le_iff₀ (by positivity), ← sub_nonneg]
  have h : 0 ≤ 17/4+2*(x+y)-(x+y)^2 := by
    nlinarith [mul_nonneg (add_nonneg hx hy) (sub_nonneg.mpr hu)]
  have eqn :
      (-1/2+3*(x+y))*(2*(1+x)^2*(1+y)^2) -
      ((1+x)^4+(1+y)^4-3+3/4*(x-y)^2) =
      (x+y)^2*(17/4+2*(x+y)-(x+y)^2) +
      x*y*(6*x^2*y+16*x^2+6*x*y^2+29*x*y+22*x+16*y^2+22*y+13) := by ring
  rw [eqn]
  exact add_nonneg (mul_nonneg (sq_nonneg _) h) (by positivity)

/-- Single-site estimate in Lemma 6.1, with compensation A and weight W. -/
theorem point_reserve {L a d A W : ℝ} (hL : 6912 ≤ L) (ha : a ≤ 1)
    (hd' : d ≤ 1/2) (hW : 1-W ≤ 1.02*d)
    (hc : A = 1-W+0.10*d) (hA : 0 ≤ A) :
    a - 0.96*(a-72/L)*A ≤ W-0.044*d := by
  have hL' : 0 < L := by linarith
  have ht : 72/L ≤ 1/96 := (div_le_iff₀ hL').2 (by linarith)
  have hs : 0 ≤ 1-0.96*A := by linarith
  have h1 := mul_le_mul_of_nonneg_right ha hs
  have h2 := mul_le_mul_of_nonneg_right ht hA
  linarith

/-- Combining (6.1), Lemma 6.1 and (6.2) leaves a reserve of 0.02. -/
theorem absorb {N vol surf B T F Z gap e₁ e₂ e₃ : ℝ}
    (balance : 2*(N-√2*vol) = F-T+Z+gap)
    (shallow : Z-0.96*T ≤ 2/√3*surf-0.04*B+e₁)
    (folded : |F| ≤ 0.02*(B+T)+e₂) (wall : gap ≤ e₃) :
    2*(N-√2*vol) ≤ 2/√3*surf-0.02*(B+T)+(e₁+e₂+e₃) := by
  linarith [le_abs_self F]

/-- Three uniform linear error bounds imply the scalar conclusion of (1.1). -/
theorem oler_bound {N V S t B T F Z gap c₁ c₂ c₃ : ℝ}
    (hB : 0 ≤ B) (hT : 0 ≤ T)
    (balance : 2*(N-√2*(V*t^3)) = F-T+Z+gap)
    (shallow : Z-0.96*T ≤ 2/√3*(S*t^2)-0.04*B+c₁*t)
    (folded : |F| ≤ 0.02*(B+T)+c₂*t) (wall : gap ≤ c₃*t) :
    N ≤ √2*V*t^3 + 1/√3*S*t^2 + ((c₁+c₂+c₃)/2)*t := by
  have h := absorb balance shallow folded wall
  rw [show (2 : ℝ)/√3 = 2*(1/√3) by ring] at h
  linarith


/-- Extend the large-scale folding estimate to all t ≥ 1. The constants are fixed before the index in α selects the body and configuration. -/
theorem uniform_oler {α : Type*} (N : α → ℝ → ℝ) (V S : α → ℝ)
    (hV : ∀ i, 0 ≤ V i) (hS : ∀ i, 0 ≤ S i)
    (rPlus t₀ c₁ c₂ c₃ : ℝ) (hr : 0 ≤ rPlus) (ht₀ : 1 ≤ t₀)
    (initial : ∀ i t, 1 ≤ t → t ≤ t₀ → N i t ≤ (2*rPlus*t+1)^3)
    (windows : ∀ i t, t₀ ≤ t → ∃ B T F Z gap : ℝ,
      0 ≤ B ∧ 0 ≤ T ∧ 2*(N i t-√2*(V i*t^3)) = F-T+Z+gap ∧
      Z-0.96*T ≤ 2/√3*(S i*t^2)-0.04*B+c₁*t ∧
      |F| ≤ 0.02*(B+T)+c₂*t ∧ gap ≤ c₃*t) :
    ∃ C : ℝ, ∀ i t, 1 ≤ t →
      N i t ≤ √2*V i*t^3 + 1/√3*S i*t^2 + C*t := by
  let small := (2*rPlus*t₀+1)^3
  let large := (c₁+c₂+c₃)/2
  refine ⟨max small large,?_⟩
  intro i t ht
  have htp : 0 ≤ t := by linarith
  rcases le_total t t₀ with h|h
  · have ht₀p : 0 ≤ t₀ := by linarith
    have hsi : 0 ≤ small := by unfold small; positivity
    have hbound : N i t ≤ small := (initial i t ht h).trans (by unfold small; gcongr)
    have hmul : small ≤ max small large*t := by
      calc
        small ≤ small*t := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) htp
    have := hV i
    have := hS i
    exact (hbound.trans hmul).trans (le_add_of_nonneg_left (by positivity))
  · obtain ⟨B,T,F,Z,gap,hB,hT,bal,sha,fol,wa⟩ := windows i t h
    exact (oler_bound hB hT bal sha fol wa).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right small large) htp))

end Liu.A
