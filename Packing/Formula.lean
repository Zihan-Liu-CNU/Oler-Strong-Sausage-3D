module

public import Packing.PairCharge

/-!
# Equations (7.2)–(7.3) from cells and directions

The azimuth is twice the area of the allowed cone in the unit disk. Q uses normalized spherical
measure.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link
open Oler Oler.Local Oler.Power Oler.Rays MeasureTheory Real Metric Finset Flux Sector

namespace Flux
variable {X : Finset Space} {p q v : Space} {r : ℝ}

theorem clear_iff (hv : ‖v‖ = 1) (hn : q ≠ p) :
    R ≤ dist (onSphere p R v) q ↔ ⟪v,direction (q-p)⟫ ≤ R*‖q-p‖ := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  rw [← sq_le_sq₀ Rpos.le dist_nonneg,dist_eq_norm,onSphere,
    show R • v + p - q = R • v - (q-p) by abel,norm_sub_sq_real,
    norm_smul,Real.norm_eq_abs,abs_of_pos Rpos,hv,mul_one,real_inner_smul_left,
    direction,real_inner_smul_right,inv_mul_le_iff₀ hp]
  have he : 2*R*R = 1 := by linarith [R_sq]
  constructor
  · intro h
    have hh := mul_le_mul_of_nonneg_left h Rpos.le
    linarith only [hh,congrArg (· * ⟪v,q-p⟫) he]
  intro h
  have hh := mul_le_mul_of_nonneg_left h Rpos.le
  linarith only [hh,congrArg (· * ‖q-p‖^2) he]

/-- Definition of Z by inequalities, vacuous when there are no short neighbors. -/
theorem sky_eq (X : Finset Space) (p : Space) :
    sky X p = unit ∩ {v | ∀ q ∈ X.erase p, ‖q-p‖ < 2*R →
      ⟪v,direction (q-p)⟫ ≤ R*‖q-p‖} := by
  ext v
  refine and_congr_right fun h => ?_
  have hv : ‖v‖ = 1 := by simpa [unit,mem_sphere] using h
  have he : dist (onSphere p R v) p = R := by
    rw [dist_eq_norm,onSphere,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos Rpos,hv,mul_one]
  constructor
  · exact fun hc q hq _ => (clear_iff hv (mem_erase.mp hq).1).mp (hc.2 q (mem_erase.mp hq).2)
  intro ha
  refine ⟨mem_sphere.mpr he,?_⟩
  intro q hq
  by_cases hn : q = p
  · rw [hn,he]
  by_cases hd : ‖q-p‖ < 2*R
  · exact (clear_iff hv hn).mpr (ha q (mem_erase.mpr ⟨hn,hq⟩) hd)
  have hh := dist_triangle q (onSphere p R v) p
  rw [dist_eq_norm q p,he,dist_comm q] at hh
  linarith

def Directions (X : Finset Space) (p : Space) (V : Finset Space) : Prop :=
  neighbours X p ⊆ V ∧ ∀ v ∈ V, ‖v‖ = 1 ∧ p+(0.55:ℝ) • v ∈ Tube.hull X

/-- The quantity Qₚ of the paper. -/
def Q (X : Finset Space) (r : ℝ) (p : Space) (V : Finset Space) :=
  angularScore X r p V (Loss.charge X r p)

theorem formula_7_3 (hx : UnitSet X) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    {i : Fin X.card} {V : Finset Space} (hv : Directions X (site X i) V) :
    Q X r (site X i) V ≤ localScore hx r i :=
  augmented_bound hx hr hu hv.1 hv.2 (Loss.charge_le hx (site_mem i) (by linarith [B.rStar_bounds.1]))

theorem formula_7_2 (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hx : UnitSet X) (hne : X.Nonempty) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (V : Fin X.card → Finset Space) (hv : ∀ i, Directions X (site X i) (V i)) :
    (∑ i, Q X r (site X i) (V i)) ≤
      mass X r - factorR r * ((X.card:ℝ)-delta r) := by
  have hl := mesh_laws hw hs hx
  exact (sum_le_sum fun i _ => (formula_7_3 hx hr hu (hv i)).trans
    (retain_le hx hl hr i)).trans ((distribution hx r).bound hl hne)

theorem true_directions (hx : UnitSet X) (hp : p ∈ X) :
    Directions X p (neighbours X p) := ⟨Finset.Subset.refl _,neighbour_segments hx hp⟩

theorem formula_at_threshold (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hx : UnitSet X) (hn : 4 ≤ X.card) (hr : B.Threshold X.card r) :
    (∑ i, Q X r (site X i) (neighbours X (site X i))) ≤ mass X r - X.card := by
  have hl := mesh_laws hw hs hx
  have hne := card_pos.mp (show 0 < X.card by omega)
  have ha := (B.threshold_above_star (card_pos.mpr hne) hr).le
  exact (sum_le_sum fun i _ => (formula_7_3 hx ha (B.radius_four hn hr).le
    (true_directions hx (site_mem i))).trans (retain_le hx hl ha i)).trans
      ((distribution hx r).threshold hl hne hr)

/-- Local problem in directions, angles and lengths with increasingly dense auxiliary directions. -/
def AngularPayment (X : Finset Space) (r : ℝ) (p : Space) (target : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ V, Directions X p V ∧ target ≤ Q X r p V + ε) ∨
  (7 ≤ 12-kappa X p ∧ 12-kappa X p ≤ 11 ∧
    target ≤ Q X r p (neighbours X p) + bonus X p)

theorem paid (hx : UnitSet X) (hp : p ∈ X) (hr : 0 ≤ r) {z : ℝ}
    (h : AngularPayment X r p z) : Pays hx r p z := by
  intro ε hε
  refine ⟨_,Loss.charge_le hx hp hr,?_⟩
  rcases h with hh|⟨hl,hu,hh⟩
  · obtain ⟨V,hv,ha⟩ := hh ε hε
    exact Or.inl ⟨V,hv.1,hv.2,ha⟩
  exact Or.inr ⟨hl,hu,hh.trans (le_add_of_nonneg_right hε.le)⟩

end Flux

/-- Target for spherical estimates and interval tables. -/
def AngularFlux : Prop :=
  ∀ (X : Finset Space), UnitSet X → 4 ≤ X.card →
    (∀ p ∈ X, ∀ q ∈ X, dist p q < (X.card:ℝ)-1) →
    ∀ r, B.Threshold X.card r → ∀ i ∉ deep X, ¬ (closedBall (site X i) R ⊆ parallel X r) →
      (deep X = ∅ → AngularPayment X r (site X i) 0) ∧ (∀ j ∈ deep X,
        AngularPayment X r (site X i) (min (B.p X.card) (0.062/dist (site X i) (site X j))))

theorem AngularFlux.localFlux (h : AngularFlux) (hw : WeightedKissing) : LocalFlux := by
  apply flux_of_angular hw
  intro X hx hn hd r hr i hi hb
  obtain ⟨h₁,h₂⟩ := h X hx hn hd r hr i hi hb
  exact ⟨fun he => paid hx (site_mem i) hr.1.le (h₁ he),
    fun j hj => paid hx (site_mem i) hr.1.le (h₂ j hj)⟩

theorem sausage_of_angular (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (h : AngularFlux) {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/√2 < volume.real (parallel X r) :=
  sausage hw hs (h.localFlux hw) hx hne hr

end Liu.Link
