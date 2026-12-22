module

public import Packing.NormalCone
public import Packing.Sausage

/-!
# Integral, exterior angle and exact two-site remainder in (7.3)

Solid angle is normalized to one. Keep the actual deduction on each short edge.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.Sector
open Oler Oler.Local Oler.Power Oler.Rays MeasureTheory Real Metric Finset Flux

variable {X V : Finset Space} {p : Space} {r : ℝ} {i : Fin X.card}

theorem one_pool (hx : UnitSet X) (hp : p ∈ X) {c : Index X}
    (hc : idx X c = ({p},none)) :
    pool hx c = B.rho * volume.real (region X {p}) - A₀ * angular.real (sky X p) := by
  have h₀ : (mesh X hx).crit c = ∅ := by
    change critical (idx X c).1 = ∅
    rw [hc]
    apply eq_empty_of_forall_notMem
    intro E he
    obtain ⟨h₁,h₂,_⟩ := mem_critical.mp he
    have hh := card_le_card h₁
    simp [h₂] at hh
  rw [pool,h₀,ite_eq_right Finset.not_nonempty_empty]
  change rho * volume.real (body X (idx X c)) - (∑ q ∈ X, co X (idx X c) q) = _
  rw [hc,co_sum (one_valid hp),sum_singleton,co_local X _ (one_valid hp),omega_one hx hp]
  apply congrArg (fun z => rho * volume.real (region X {p}) - z)
  simp only [erase_singleton,sum_empty,mul_zero,sub_zero,Power.star,A₀]
  field_simp

theorem one_give (hx : UnitSet X) (hp : p ∈ X) {c : Index X}
    (hc : idx X c = ({p},none)) :
    give hx r c p = B.rho * volume.real (region X {p} ∩ parallel X r) -
      A₀ * angular.real (sky X p) := by
  have he : points X c = {p} := by rw [points,hc]
  have hd : debit X r c p = region X {p} \ parallel X r := by
    rw [debit,he,outside,hc]
    change (region X {p} \ parallel X r) ∩ Cells.cell {p} p = _
    apply Set.inter_eq_self_of_subset_left
    intro x h
    refine ⟨?_,fun q hq => by rw [mem_singleton.mp hq]⟩
    by_cases hxp : x = p
    · exact hxp.symm ▸ mem_closedBall_self Rpos.le
    exact ball_subset_closedBall (ray_forward h.1 hxp).1
  rw [give,he,ite_eq_left (mem_singleton_self _),one_pool hx hp hc,card_singleton,Nat.cast_one,
    div_one,hd]
  have h := measureReal_inter_add_sdiff (μ := volume) (parallel_compact X r).measurableSet
    (region_finite X {p})
  change _ - B.rho * _ = _
  linarith only [congrArg (B.rho * ·) h]

def shortPairs (X : Finset Space) (p : Space) :=
  (retained X p).filter fun c => (points X c).card = 2

def pairSum (hx : UnitSet X) (r : ℝ) (p : Space) :=
  ∑ c ∈ shortPairs X p, give hx r c p

theorem split_score (hx : UnitSet X) (r : ℝ) (i : Fin X.card) :
    let p := site X i
    localScore hx r i =
      b*kappa X p - B.excess r + pairSum hx r p +
        (B.rho * volume.real (region X {p} ∩ parallel X r) - A₀ * angular.real (sky X p)) +
          factorR r * delta r * exterior X i := by
  let p := site X i
  have hp : p ∈ X := site_mem i
  obtain ⟨c,hc⟩ := (one_valid hp).index hx
  have he : points X c = {p} := by rw [points,hc]
  have hc' : c ∈ retained X p := by rw [retained,mem_filter,he]; norm_num [short]
  have hset : shortPairs X p = (retained X p).erase c := by
    ext d
    rw [shortPairs,mem_filter,mem_erase]
    constructor
    · rintro ⟨hd,hh⟩
      exact ⟨fun h => by simp [h,he] at hh,hd⟩
    rintro ⟨hn,hd⟩
    obtain ⟨⟨h₁,_⟩,h₂⟩ := (mem_filter.mp hd).2
    refine ⟨hd,?_⟩
    by_contra h
    have h₃ := card_pos.mpr (show (points X d).Nonempty from ⟨p,h₂⟩)
    have hs : points X d = {p} := eq_of_subset_of_card_le
      (singleton_subset_iff.mpr h₂) (by rw [card_singleton]; omega) |>.symm
    exact hn (idx_inj X (((idx_valid hx d).single hs).trans hc.symm))
  have hh := sum_erase_add (retained X p) (fun c => give hx r c p) hc'
  rw [one_give hx hp hc,← hset] at hh
  dsimp only
  unfold localScore pairSum
  rw [← hh,add_assoc (b * _ - _) (∑ _ ∈ _, _)]

/-- C bounds the two-site term below in the units of the paper's Cₚ/(4π). -/
def angularScore (X : Finset Space) (r : ℝ) (p : Space) (V : Finset Space) (C : ℝ) :=
  b*kappa X p - B.excess r + C +
    (∫ u in sky X p, P r (projection V u) - A₀ ∂angular) +
    factorR r * delta r * angular.real (zeros V)

theorem angular_bound (hx : UnitSet X) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (hs : neighbours X (site X i) ⊆ V)
    (hv : ∀ v ∈ V, ‖v‖ = 1 ∧ site X i+(0.55:ℝ) • v ∈ Tube.hull X)
    {C gain : ℝ} (hc : C ≤ pairSum hx r (site X i))
    (hg : (∫ u in sky X (site X i), P r (projection V u) ∂angular) + gain ≤
      B.rho * volume.real (region X {site X i} ∩ parallel X r)) :
    angularScore X r (site X i) V C + gain ≤ localScore hx r i := by
  let _ := angular_prob
  have hi : IntegrableOn (fun u => P r (projection V u)) (sky X (site X i)) angular :=
    (continuous_density hr hu V).continuousOn.integrableOn_compact (sky_compact ..)
  rw [angularScore,integral_sub hi (integrableOn_const),setIntegral_const,smul_eq_mul,
    split_score,exterior_eq i hs (fun v h => (hv v h).2)]
  linarith only [hc,hg]

theorem augmented_bound (hx : UnitSet X) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (hs : neighbours X (site X i) ⊆ V)
    (hv : ∀ v ∈ V, ‖v‖ = 1 ∧ site X i+(0.55:ℝ) • v ∈ Tube.hull X)
    {C : ℝ} (hc : C ≤ pairSum hx r (site X i)) :
    angularScore X r (site X i) V C ≤ localScore hx r i := by
  have hh := exposed_integral hx (site_mem i) hr hu hv
  simpa using angular_bound hx hr hu hs hv hc (gain := 0) (by simpa using hh)

def bonus (X : Finset Space) (p : Space) :=
  2*boost X p *
    angular.real (sky X p ∩ {u | projection (neighbours X p) u ≤ R})

theorem heavy_bound (hw : WeightedKissing) (hx : UnitSet X) (hr : B.Threshold X.card r)
    (hm : 7 ≤ 12-kappa X (site X i)) (hm' : 12-kappa X (site X i) ≤ 11)
    {C : ℝ} (hc : C ≤ pairSum hx r (site X i)) :
    angularScore X r (site X i) (neighbours X (site X i)) C + bonus X (site X i) ≤
      localScore hx r i := by
  have hp := site_mem i
  exact angular_bound hx (B.threshold_above_star (card_pos.mpr ⟨_,hp⟩) hr).le
    (by linarith [radius_mass hx hr hm]) (Finset.Subset.refl _) (neighbour_segments hx hp) hc
    (boosted_integral hw hx i hr rfl hm hm')

/-- Each error may use its own finite auxiliary directions. The second choice uses all actual directions and the depth gain. -/
def Pays (hx : UnitSet X) (r : ℝ) (p : Space) (target : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C ≤ pairSum hx r p,
    (∃ V : Finset Space, neighbours X p ⊆ V ∧
      (∀ v ∈ V, ‖v‖ = 1 ∧ p+(0.55:ℝ) • v ∈ Tube.hull X) ∧
      target ≤ angularScore X r p V C + ε) ∨
    (7 ≤ 12-kappa X p ∧ 12-kappa X p ≤ 11 ∧
      target ≤ angularScore X r p (neighbours X p) C + bonus X p + ε)

theorem pays_le (hw : WeightedKissing) (hx : UnitSet X) (hn : 4 ≤ X.card)
    (hr : B.Threshold X.card r) {target : ℝ} (hh : Pays hx r (site X i) target) :
    target ≤ localScore hx r i := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C,hc,⟨V,hs,hv,ha⟩|⟨hm,hm',ha⟩⟩ := hh ε hε
  · exact ha.trans (add_le_add_left (augmented_bound hx
      (B.threshold_above_star (show 1 ≤ X.card by omega) hr).le
      (B.radius_four hn hr).le hs hv hc) _)
  exact ha.trans (add_le_add_left (heavy_bound hw hx hr hm hm' hc) _)

end Liu.Link.Sector

namespace Liu.Link
open Oler Oler.Local MeasureTheory Real Metric Finset Sector

/-- Combine angle and pair terms at a nondeep site using a nearest deep site when available. -/
theorem flux_of_angular (hw : WeightedKissing)
    (h : ∀ (X : Finset Space) (hx : UnitSet X), 4 ≤ X.card →
      (∀ p ∈ X, ∀ q ∈ X, dist p q < (X.card:ℝ)-1) →
      ∀ r, B.Threshold X.card r → ∀ i ∉ deep X, ¬ (closedBall (site X i) R ⊆ parallel X r) →
        (deep X = ∅ → Pays hx r (site X i) 0) ∧ (∀ j ∈ deep X,
          Pays hx r (site X i) (min (B.p X.card) (0.062/dist (site X i) (site X j))))) :
    LocalFlux := by
  intro X hx hn hd r hr i hi hb
  obtain ⟨h₁,h₂⟩ := h X hx hn hd r hr i hi hb
  refine ⟨fun he => pays_le hw hx hn hr (h₁ he),fun hj => ?_⟩
  obtain ⟨j,hj',hmin⟩ := (deep X).exists_min_image (fun j => dist (site X i) (site X j)) hj
  exact ⟨j,hj',hmin,pays_le hw hx hn hr (h₂ j hj')⟩

end Liu.Link
