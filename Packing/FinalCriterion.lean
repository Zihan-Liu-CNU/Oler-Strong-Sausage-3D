module

public import Packing.TightEdges

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical RealInnerProductSpace Topology

/-! ## LocalGeometry — Geometric inputs in the ordinary and two-component cases -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Two Graph
open Liu.Checks (Group Verified edges)
variable {X V T : Finset Space} {p : Space} {r s m z a d : ℝ} {k i j n : ℕ}

structure OneShape (X : Finset Space) (p : Space) (V : Finset Space) (r : ℝ) : Prop where
  iso : IsoData V theta (π/2)
  small : uncovered V R < a₀ → Nonempty (SmallData X p V r)
  large : a₀ ≤ uncovered V R → Nonempty (Comparison X p V r 1)

def TwoShape (X : Finset Space) (p : Space) (V : Finset Space) (r : ℝ) :=
  Nonempty (Comparison X p V r 2) ∧
  ∀ S ∈ pieces V (π/4), 3 ≤ (block X p V S).card → (block X p V S).card+2 ≤ X.card →
    Sparse p (block X p V S) ∧ IsoData ((block X p V S).image (ray p)) theta (π/4)

structure LightShape (X : Finset Space) (p : Space) (r : ℝ) : Prop where
  direct : DirectInputs X p r
  one : ∀ V, Bridged X p V → ¬ Singletons X p V → (pieces V (π/4)).card = 1 →
    Sparse p (weighted X p) ∧ OneShape X p V r
  two : ∀ V, Bridged X p V → ¬ Singletons X p V → (pieces V (π/4)).card = 2 →
    TwoShape X p V r

structure HeavyShape (X : Finset Space) (p : Space) (r : ℝ) : Prop where
  count : Sparse p (weighted X p)
  one : (pieces (neighbours X p) (π/4)).card = 1 →
    Refined X p ∧ OneShape X p (neighbours X p) r
  many : 1 < (pieces (neighbours X p) (π/4)).card →
    GroupIso (neighbours X p) ∧ Nonempty (SmallData X p (neighbours X p) r)

theorem OneShape.test {t : Checks.Test} (h : OneShape X p V r) (hx : UnitSet X)
    (hp : p ∈ X) (D : Directions X p V)
    (hc : Certificate p (weighted X p) s)
    (ht : t.mode ≠ .two) (ht' : t.mode ≠ .split)
    (v : Verified t X.card r (12-kappa X p) z s) : ConnectedTest X p V r z := by
  obtain ⟨he,hl⟩ := v.other ht
  have hu : uncovered V R ≤ upper s := (grow_bounds D h.iso hc.1 (hc.all hx hp D)).1
  have hw : Checks.W t s = min a₀ (upper s) := by simp [Checks.W,ht']
  rw [hw] at he
  have hwn : 0 ≤ uncovered V R := by unfold uncovered; positivity
  exact ⟨s,hc,h.iso,h.small,h.large,(he (le_min Checks.ac_nn (hwn.trans hu))).2,hl ht'⟩

theorem LightShape.test (h : LightShape X p r) (hx : UnitSet X) (hp : p ∈ X)
    (g : Group k j X.card r a d) (hm : 12-kappa X p ≤ 7) : LightTest X p r := by
  refine ⟨h.direct,?_,?_⟩
  · intro V D hs he
    obtain ⟨hc,hd⟩ := h.one V D hs he
    obtain ⟨s,cs,v⟩ := mode_light (mode := .light) g hx hp (Finset.Subset.refl _)
      (two_or_more hs) (.inl ⟨rfl,weighted_size hp⟩) hm hc
    rw [total_weight] at v
    exact hd.test hx hp D.dirs cs (by simp) (by simp) v
  intro V D hs he
  obtain ⟨hc,hd⟩ := h.two V D hs he
  refine ⟨hc,?_⟩
  intro S hS hl hu
  obtain ⟨hh,hi⟩ := hd S hS hl hu
  obtain ⟨s,cs,v⟩ := mode_light (mode := .two) g hx hp (filter_subset ..)
    (show 2 ≤ (block X p V S).card by omega) (.inr ⟨rfl,hl,hu⟩) hm hh
  exact ⟨hi,s,cs,v.pair rfl⟩

end Liu.Link.Layers

/-! ## GeometricCriterion — Theorem B from geometric conditions and verified real inequalities -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Two Graph
open Liu.Checks (Group Verified edges)
variable {X V T : Finset Space} {p : Space} {r s m z a d : ℝ} {k i j n : ℕ}

theorem HeavyShape.test (h : HeavyShape X p r) (hx : UnitSet X) (hp : p ∈ X)
    (g : Group k j X.card r a d) (hl : 7 < 12-kappa X p) (hu : 12-kappa X p ≤ 11) :
    HeavyTest X p r := by
  let T := weighted X p
  let i := min T.card 11
  have hw : 12-kappa X p ≤ (T.card:ℝ) := by
    rw [← total_weight]
    exact (weight_bounds hx hp (Finset.Subset.refl _)).2
  have hk : 7 < T.card := by exact_mod_cast hl.trans_le hw
  have h₁ : 8 ≤ i := by unfold i; omega
  have h₂ : i ≤ 11 := min_le_right ..
  have h₃ := (Nat.add_le_add_right (min_le_left T.card 11) 1).trans (weighted_size hp)
  have hi : 12-kappa X p ≤ i := by unfold i; push_cast; exact le_min hw hu
  have hz : 2*Depth.depth (12-kappa X p) ≤ 2*boost X p :=
    mul_le_mul_of_nonneg_left (depth_le_boost ..) (by norm_num)
  have D := true_directions hx hp
  constructor
  · intro hc
    obtain ⟨hr,hs⟩ := h.one hc
    have he : 0.13 ≤ 2*boost X p ∨ Exposed X p :=
      (gain_alternative hx hp).imp (fun h => h.ge) (fun h => h.2)
    obtain ⟨b,intr,s,hb,v⟩ := g.heavyJob h₁ h₂ h₃ hl.le hi hz he
    refine hs.test hx hp D ?_ (by simp) (by simp) v
    rcases hb with rfl|⟨rfl,hk',hm,he'⟩
    · exact cert h.count (show 2 ≤ T.card by omega) (.inr ⟨h₁,min_le_left ..⟩)
        (total_weight ..) v
    have ht : i = T.card := by unfold i at *; omega
    rw [ht] at hk' hm v
    have hd := hr hk' hm he'
    refine ⟨v.pos,_,hd,?_⟩
    rw [total_weight]
    apply v.area.trans
    have hq : (edges T.card 3 : ℝ) = 3*(T.card:ℝ)-9 := by
      rcases hk' with hh|hh <;> rw [hh] <;> norm_num [edges]
    change graphLower T.card _ (edges T.card 3) ≤ _
    rw [hq]
  intro hc
  obtain ⟨hg,hd⟩ := h.many hc
  obtain ⟨s,v⟩ := g.splitJob h₁ h₂ h₃ hl.le hi hz
  have cs := cert h.count (show 2 ≤ T.card by omega) (.inr ⟨h₁,min_le_left ..⟩) (total_weight ..) v
  have hw' : 0 ≤ uncovered (neighbours X p) R := by unfold uncovered; positivity
  have ha : 0 ≤ splitUpper s := hw'.trans (formula_10_6 D hg hc (cs.all hx hp D))
  have hh := (v.other (by simp)).1 ha
  change splitUpper s < 5 ∧ _ at hh
  exact ⟨hg,hd,s,cs,by linarith only [hh.1,pi_gt_three],hh.2⟩

end Liu.Link.Layers

namespace Liu.Link
open Oler Oler.Local MeasureTheory Real Metric Layers

def GeometricCriterion : Prop :=
  ∀ (X : Finset Space), UnitSet X → 4 ≤ X.card →
    (∀ p ∈ X, ∀ q ∈ X, dist p q < (X.card:ℝ)-1) →
    ∀ r, B.Threshold X.card r → ∀ i ∉ deep X,
      ¬ (closedBall (site X i) R ⊆ parallel X r) →
      (12-kappa X (site X i) ≤ 7 → LightShape X (site X i) r) ∧
      (8 ≤ X.card → 7 < 12-kappa X (site X i) → 12-kappa X (site X i) ≤ 11 →
        HeavyShape X (site X i) r)

theorem GeometricCriterion.sites (h : GeometricCriterion) : SiteCriterion := by
  intro X hx hn hd r hr i hi hb
  obtain ⟨k,j,a,d,g⟩ := Checks.group_exists hn hr
  obtain ⟨hl,hh⟩ := h X hx hn hd r hr i hi hb
  exact ⟨fun hm => (hl hm).test hx (site_mem i) g hm,
    fun hn' hm hu => (hh hn' hm hu).test hx (site_mem i) g hm hu⟩

theorem sausage_of_geometry (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (h : GeometricCriterion) {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/√2 < volume.real (parallel X r) :=
  sausage_of_sites hw hs h.sites hx hne hr

end Liu.Link

/-! ## CapContinuity — Area increments and continuity of finite cap unions up to a hemisphere -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Two Graph
open Liu.Checks (Group Verified edges)
variable {X V T : Finset Space} {p : Space} {r s m z a d : ℝ} {k i j n : ℕ}

local instance : IsProbabilityMeasure angular := angular_prob

theorem band_bound (hv : ∀ v ∈ V, ‖v‖ = 1) (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ π/2) :
    capArea V s - capArea V a ≤ (2*π*V.card)*(cos a-cos s) := by
  have hc := cos_le_cos_of_nonneg_of_le_pi ha (by linarith [pi_pos]) has
  have hn := cos_nonneg_of_mem_Icc (show s ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],hs⟩)
  have hsub : caps V s \ caps V a ⊆ ⋃ v ∈ V, disk v s \ disk v a := by
    rintro u ⟨⟨hu,v,hv,hd⟩,hh⟩
    exact Set.mem_iUnion₂.mpr ⟨v,hv,⟨hu,hd⟩,fun he => hh (disk_in_caps hv _ he)⟩
  have hw : angular.real (caps V s \ caps V a) ≤ ∑ _ ∈ V, (cos a - cos s)/2 := by
    apply (measureReal_mono hsub (measure_ne_top _ _)).trans
    apply (measureReal_biUnion_finset_le _ _).trans
    apply sum_le_sum
    intro v h
    have he : disk v a ⊆ disk v s := fun u hu => ⟨hu.1,hc.trans hu.2⟩
    rw [measureReal_sdiff he (disk_closed ..).measurableSet]
    unfold disk
    rw [cap_measure (hv v h) hn (cos_le_one _),
      cap_measure (hv v h) (hn.trans hc) (cos_le_one _)]
    linarith
  rw [measureReal_sdiff (caps_mono_radius V ha has (by linarith [pi_pos]))
    (caps_closed ..).measurableSet,sum_const,nsmul_eq_mul] at hw
  unfold capArea
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*π by positivity)]

theorem area_cont (hv : ∀ v ∈ V, ‖v‖ = 1) (ha : 0 ≤ a) (hs : s ≤ π/2) :
    ContinuousOn (capArea V) (Set.Icc a s) := by
  intro y hy
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hc : Continuous (fun x => 2*π*(V.card:ℝ)*cos x) := by fun_prop
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := y)) ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx hh
  have hd := h hh
  simp only [Real.dist_eq,abs_lt] at hd ⊢
  rcases le_total x y with hxy|hxy
  · have hb := band_bound hv (ha.trans hx.1) hxy (hy.2.trans hs)
    have hm := area_mono V (ha.trans hx.1) hxy (by linarith [hy.2,pi_pos])
    constructor <;> linarith
  have hb := band_bound hv (ha.trans hy.1) hxy (hx.2.trans hs)
  have hm := area_mono V (ha.trans hy.1) hxy (by linarith [hx.2,pi_pos])
  constructor <;> linarith

def Slope (V : Finset Space) (a s : ℝ) :=
  ∀ t ∈ Set.Ioo a s, capArea V t < 4*π →
    ∃ L, HasDerivAt (capArea V) L t ∧ circle (capArea V t) ≤ L

theorem Slope.iso (h : Slope V a s) (hv : ∀ v ∈ V, ‖v‖ = 1) (ha : 0 ≤ a) (hs : s ≤ π/2) :
    IsoData V a s := ⟨area_cont hv ha hs,h⟩

end Liu.Link.Layers

/-! ## IsoEnergy — Connected spherical isoperimetry from perimeter variation and the terminal radius -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Two Graph
open Liu.Checks (Group Verified edges)
variable {X V T : Finset Space} {p : Space} {r s m z a d : ℝ} {k i j n : ℕ}

variable {P A : ℝ → ℝ} {E : Finset ℝ}

/-- Expansion from s to first full coverage allows a left limit for the final perimeter. -/
theorem from_variation (h : Caps.Variation A P s r 1 E)
    (hs : s ≤ r) (hp : ∀ x ∈ Set.Icc s r, 0 ≤ P x) (he : A r = 4*π) :
    circle (A s) ≤ P s := by
  let f := fun x => A x*(4*π-A x) - P x*P x
  have hc : ContinuousOn f (Set.Icc s r) :=
    (h.area.mul (continuousOn_const.sub h.area)).sub (h.perimeter.mul h.perimeter)
  have hd (x) (hx : x ∈ Set.Ioo s r) (hh : x ∉ E) :
      ∃ d, HasDerivAt f d x ∧ 0 ≤ d := by
    obtain ⟨ha,d,hp',hd⟩ := h.regular x hx hh
    refine ⟨_,(ha.mul (ha.const_sub (4*π))).sub (hp'.mul hp'),?_⟩
    linarith only [mul_le_mul_of_nonneg_left hd (hp x ⟨hx.1.le,hx.2.le⟩)]
  have hl := (Caps.piecewise E hc hd).resolve_right hs.not_gt
  unfold f at hl
  rw [he] at hl
  apply Real.sqrt_le_iff.mpr
  exact ⟨hp _ ⟨le_rfl,hs⟩,by linarith only [hl,sq_nonneg (P r)]⟩

def ConnectedVariation : Prop :=
  ∀ V : Finset Space, (∀ v ∈ V, ‖v‖ = 1) → ∀ t : ℝ, 0 < t → t < π/2 →
    (pieces V t).card = 1 → capArea V t < 4*π →
    ∃ r P E, t < r ∧ capArea V r = 4*π ∧ (∀ s ∈ Set.Icc t r, 0 ≤ P s) ∧
      HasDerivAt (capArea V) (P t) t ∧ Caps.Variation (capArea V) P t r 1 E

theorem ConnectedVariation.one (h : ConnectedVariation) (hv : ∀ v ∈ V, ‖v‖ = 1)
    (hs : 0 < s) (ht : s < π/2) (hc : (pieces V s).card = 1) (ha : capArea V s < 4*π) :
    ∃ L, HasDerivAt (capArea V) L s ∧ circle (capArea V s) ≤ L := by
  obtain ⟨_,_,_,hr,he,hp,hd,hv'⟩ := h V hv s hs ht hc ha
  exact ⟨_,hd,from_variation hv' hr.le hp he⟩

open Filter

theorem separate_near {A B : Finset Space} (hd : Disjoint (caps A s) (caps B s)) :
    ∀ᶠ x in 𝓝 s, Disjoint (caps A x) (caps B x) := by
  have hcomp : IsCompact unit := isCompact_sphere _ _
  let : CompactSpace (↥unit) := isCompact_iff_compactSpace.mp hcomp
  let S := fun V : Finset Space => {p : ℝ × (↥unit) | (p.2:Space) ∈ caps V p.1}
  have hc (V) : IsClosed (S V) := by
    have h : S V = ⋃ v ∈ V, {p : ℝ × (↥unit) | cos p.1 ≤ ⟪(p.2:Space),v⟫} := by
      ext p
      simp [S,caps]
    rw [h]
    exact isClosed_biUnion_finset fun _ _ => isClosed_le (by fun_prop) (by fun_prop)
  have h := isClosedMap_fst_of_compactSpace _ ((hc A).inter (hc B))
  have hne : s ∉ Prod.fst '' (S A ∩ S B) := by
    rintro ⟨⟨t,u⟩,⟨ha,hb⟩,rfl⟩
    exact Set.disjoint_left.mp hd ha hb
  filter_upwards [h.isOpen_compl.mem_nhds hne] with x hx
  apply Set.disjoint_left.mpr
  intro u ha hb
  exact hx ⟨(x,⟨u,ha.1⟩),⟨ha,hb⟩,rfl⟩

end Liu.Link.Layers

/-! ## IsoComponents — Reduction of the differential inequality for finite cap unions to variation of connected clusters -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Two Graph
open Liu.Checks (Group Verified edges)
variable {X V T : Finset Space} {p : Space} {r s m z a d : ℝ} {k i j n : ℕ}

open Filter
local instance : IsProbabilityMeasure angular := angular_prob

theorem area_split_near (hn : ∀ v ∈ V, ‖v‖ = 1)
    (hs : 0 < cos s) (hc : 1 < (pieces V s).card) :
    ∃ A B : Finset Space, A ⊂ V ∧ B ⊂ V ∧
      capArea V =ᶠ[𝓝 s] (fun t => capArea A t + capArea B t) := by
  obtain ⟨S,hS,T,hT,hst⟩ := Finset.one_lt_card.mp hc
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hT
  let A := V.filter fun v => part V s v = part V s a
  let B := V \ A
  have hA : A ⊆ V := filter_subset ..
  have hB : B ⊆ V := sdiff_subset
  have h₁ : a ∈ A := mem_filter.mpr ⟨ha,rfl⟩
  have h₂ : b ∉ A := fun h => hst (mem_filter.mp h).2.symm
  refine ⟨A,B,⟨hA,fun h => h₂ (h hb)⟩,⟨hB,fun h => (mem_sdiff.mp (h ha)).2 h₁⟩,?_⟩
  have he (t : ℝ) : caps V t = caps A t ∪ caps B t := by
    ext u
    constructor
    · rintro ⟨hu,v,hv,h⟩
      by_cases h' : v ∈ A
      · exact .inl ⟨hu,v,h',h⟩
      exact .inr ⟨hu,v,mem_sdiff.mpr ⟨hv,h'⟩,h⟩
    rintro (⟨hu,v,hv,h⟩|⟨hu,v,hv,h⟩)
    · exact ⟨hu,v,hA hv,h⟩
    exact ⟨hu,v,hB hv,h⟩
  have hd : Disjoint (caps A s) (caps B s) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨hu,v,hv,h⟩ ⟨_,y,hy,hy'⟩
    have hh := part_eq_of_mem (part_disk (hB hy) (hn _ (hB hy)) hs ⟨hu,hy'⟩)
      (part_disk (hA hv) (hn _ (hA hv)) hs ⟨hu,h⟩)
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hB hy,hh.trans (mem_filter.mp hv).2⟩)
  filter_upwards [separate_near hd] with t ht
  rw [capArea,he,measureReal_union ht (caps_closed ..).measurableSet,mul_add]
  rfl

theorem ConnectedVariation.derivative (H : ConnectedVariation) (hn : ∀ v ∈ V, ‖v‖ = 1)
    (hs : 0 < s) (ht : s < π/2) (ha : capArea V s < 4*π) :
    ∃ L, HasDerivAt (capArea V) L s ∧ circle (capArea V s) ≤ L := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|hv
    · have h : capArea ∅ = fun _ => 0 := by ext; simp [capArea,caps]
      rw [h]
      exact ⟨0,hasDerivAt_const _ _,by simp [circle]⟩
    have hp : 0 < (pieces V s).card := card_pos.mpr (hv.image _)
    rcases eq_or_lt_of_le (show 1 ≤ (pieces V s).card from hp) with hc|hc
    · exact H.one hn hs ht hc.symm ha
    have hcos := cos_pos_of_mem_Ioo (show s ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],ht⟩)
    obtain ⟨A,B,hA,hB,he⟩ := area_split_near hn hcos hc
    obtain ⟨L,hL,hl⟩ := ih A hA (fun _ h => hn _ (hA.1 h)) ((subset_area hA.1 s).trans_lt ha)
    obtain ⟨M,hM,hm⟩ := ih B hB (fun _ h => hn _ (hB.1 h)) ((subset_area hB.1 s).trans_lt ha)
    have eq : capArea V s = capArea A s + capArea B s := he.eq_of_nhds
    refine ⟨L+M,(hL.add hM).congr_of_eventuallyEq he,?_⟩
    have h := circle_sum (le_refl 0) (area_nn A s) (area_nn B s) (by linarith)
    rw [sub_zero,show circle 0 = 0 by simp [circle],zero_add,← eq] at h
    exact h.trans (add_le_add hl hm)

theorem ConnectedVariation.iso (H : ConnectedVariation) (hn : ∀ v ∈ V, ‖v‖ = 1)
    (ha : 0 ≤ a) (hs : s ≤ π/2) : IsoData V a s :=
  Slope.iso (fun _ ht hu => H.derivative hn (ha.trans_lt ht.1) (ht.2.trans_le hs) hu) hn ha hs

end Liu.Link.Layers

/-! ## ParallelLaw — Comparison data on two angle intervals from a common area derivative and variation law -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Two Graph
open Liu.Checks (Group Verified edges)
variable {X V T : Finset Space} {p : Space} {r s m z a d : ℝ} {k i j n : ℕ}

def perimeter (V : Finset Space) := deriv (capArea V)

/-- Only the differential bound within a hemisphere is needed here. -/
structure Isoperimetry : Prop where
  derivative : ∀ {V : Finset Space} {s : ℝ}, (∀ v ∈ V, ‖v‖ = 1) →
    0 < s → s < π/2 → capArea V s < 4*π →
    ∃ L, HasDerivAt (capArea V) L s ∧ circle (capArea V s) ≤ L

theorem Isoperimetry.iso (H : Isoperimetry) (hn : ∀ v ∈ V, ‖v‖ = 1)
    (ha : 0 ≤ a) (hs : s ≤ π/2) : IsoData V a s :=
  Slope.iso (fun _ ht hu => H.derivative hn (ha.trans_lt ht.1) (ht.2.trans_le hs) hu) hn ha hs

theorem ConnectedVariation.isoperimetry (H : ConnectedVariation) : Isoperimetry :=
  ⟨fun hv => H.derivative hv⟩

/-- Differential data for isoperimetry and both exterior angle comparisons. -/
structure ParallelLaw : Prop where
  connected : Isoperimetry
  smooth : ∀ V : Finset Space, (∀ v ∈ V, ‖v‖ = 1) →
    ContinuousOn (perimeter V) (Set.Ioo 0 (π/2)) ∧
    ∀ t ∈ Set.Ioo 0 (π/2), HasDerivAt (capArea V) (perimeter V t) t
  bend : ∀ V : Finset Space, (∀ v ∈ V, ‖v‖ = 1) → ∀ a ∈ Set.Ioo 0 (π/2),
    ∃ E : Finset ℝ, ∀ s ∈ Set.Ioo a (π/2), s ∉ E →
      (caps V s ≠ unit ∨ 2 ≤ (pieces V a).card) →
      ∃ d, HasDerivAt (perimeter V) d s ∧ d ≤ 2*π*(pieces V a).card - capArea V s

theorem full_perimeter (h : capArea V s = 4*π) : perimeter V s = 0 :=
  IsLocalMax.deriv_eq_zero (show IsLocalMax (capArea V) s from
    Filter.Eventually.of_forall fun t => (area_top V t).trans_eq h.symm)

theorem ParallelLaw.direct (H : ParallelLaw) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (hv : ∀ v ∈ V, ‖v‖ = 1)
    (hf : BoundaryFlux X p V r 0.521 (perimeter V angle₀)) :
    (caps V angle₀ = unit ∧ BoundaryFlux X p V r 0.521 0) ∨ Nonempty (DirectAnalysis X p V r) := by
  by_cases hh : caps V angle₀ = unit
  · left
    rw [full_perimeter (show capArea V angle₀ = 4*π by rw [capArea,hh,unit_mass,mul_one])] at hf
    exact ⟨hh,hf⟩
  have ha := radius_pos hr hu
  have hb : angle₀ < π/2 := arccos_lt_pi_div_two.mpr (by norm_num)
  obtain ⟨hc,hd⟩ := H.smooth V hv
  obtain ⟨E,he⟩ := H.bend V hv (radiusₑ r)
    ⟨ha,by linarith [radius_lt_quarter hr hu,pi_pos]⟩
  right
  refine ⟨⟨perimeter V,E,hf,area_cont hv ha.le hb.le,hc.mono ?_,?_⟩⟩
  · exact fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  intro t ht hn
  have ht' := ht.2.trans hb
  refine ⟨hd _ ⟨ha.trans ht.1,ht'⟩,he _ ⟨ht.1,ht'⟩ hn (.inl ?_)⟩
  intro h
  apply hh
  apply Set.Subset.antisymm Set.inter_subset_left
  have h' := caps_mono_radius V (ha.trans ht.1).le ht.2.le (by linarith [pi_pos])
  rw [h] at h'
  exact h'

theorem first_stop (hn : ∀ v ∈ V, ‖v‖ = 1) (h : capArea V (π/4) < 4*π) :
    ∃ β, π/4 < β ∧ β ≤ π/2 ∧ (∀ x ∈ Set.Ioo (π/4) β, caps V x ≠ unit) ∧
    (β = π/2 ∨ ∀ x ∈ Set.Icc β (π/2), 4*π-capArea V x = 0) := by
  let S := {s | s ∈ Set.Icc (π/4) (π/2) ∧ 4*π ≤ capArea V s}
  have hc : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const
    (area_cont hn (by positivity) le_rfl)
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset hc fun _ hs => hs.1
  have hn' (x) (hx : x ∈ Set.Icc (π/4) (π/2)) (he : caps V x = unit) : x ∈ S :=
    ⟨hx,by rw [capArea,he,unit_mass,mul_one]⟩
  by_cases hh : S.Nonempty
  · obtain ⟨β,hβ,hm⟩ := hk.exists_isLeast hh
    have hl := lt_of_le_of_ne hβ.1.1 (fun he => (h.not_ge (he.symm ▸ hβ.2)))
    refine ⟨β,hl,hβ.1.2,?_,.inr ?_⟩
    · exact fun x hx he => hx.2.not_ge (hm (hn' x ⟨hx.1.le,hx.2.le.trans hβ.1.2⟩ he))
    intro x hx
    exact sub_eq_zero.mpr (le_antisymm (hβ.2.trans
      (area_mono _ (by linarith [pi_pos]) hx.1 (by linarith [hx.2,pi_pos]))) (area_top ..))
  exact ⟨π/2,by linarith [pi_pos],le_rfl,
    fun x hx he => hh ⟨x,hn' x ⟨hx.1.le,hx.2.le⟩ he⟩,.inl rfl⟩

end Liu.Link.Layers

/-! ## ExteriorLaw — Exterior comparison, isoperimetry and flux from one variation law -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Two Graph
open Liu.Checks (Group Verified edges)
variable {X V T : Finset Space} {p : Space} {r s m z a d : ℝ} {k i j n : ℕ}

variable {g : ℝ}

theorem ParallelLaw.compare (H : ParallelLaw) (D : Directions X p V)
    (hc : ((pieces V (π/4)).card:ℝ) = g)
    (hg : g = 2 ∨ g = 1 ∧ a₀ ≤ uncovered V R)
    (hf : High X p V r (perimeter V (π/4))) : Nonempty (Comparison X p V r g) := by
  have hn : ∀ v ∈ V, ‖v‖ = 1 := fun v hv => (D.2 v hv).1
  obtain ⟨hc₀,hd⟩ := H.smooth V hn
  obtain ⟨E,hE⟩ := H.bend V hn (π/4) ⟨by positivity,by linarith [pi_pos]⟩
  have he : ∃ β, π/4 < β ∧ β ≤ π/2 ∧
      (∀ x ∈ Set.Ioo (π/4) β, caps V x ≠ unit ∨ 2 ≤ (pieces V (π/4)).card) ∧
      (β = π/2 ∨ (4*π-2*π*g = 2*π ∧ 2*π*(1-R) ≤ 4*π-capArea V (π/4) ∧
        ∀ x ∈ Set.Icc β (π/2), 4*π-capArea V x = 0)) := by
    rcases hg with rfl|⟨rfl,hs⟩
    · have h : (pieces V (π/4)).card = 2 := by exact_mod_cast hc
      exact ⟨π/2,by linarith [pi_pos],le_rfl,fun _ _ => .inr h.ge,.inl rfl⟩
    have h : 0 < a₀ := mul_pos (by positivity) (by linarith [rRange.2])
    obtain ⟨β,hβ,hβ',hh,hs'⟩ := first_stop hn (by rw [complementary D]; linarith)
    refine ⟨β,hβ,hβ',fun x hx => .inl (hh x hx),?_⟩
    rcases hs' with hh'|hh'
    · exact .inl hh'
    exact .inr ⟨by ring,by rw [complementary D,sub_sub_cancel]; exact hs,hh'⟩
  obtain ⟨β,hβ,hβ',hh,hs⟩ := he
  refine ⟨⟨perimeter V,β,E,⟨hβ,hβ',continuousOn_const.sub
    (area_cont hn (by positivity) hβ'),hc₀.mono ?_,?_,?_,hs⟩,hf⟩⟩
  · exact fun _ h => ⟨lt_of_lt_of_le (by positivity : 0 < π/4) h.1,h.2.trans_le hβ'⟩
  · exact fun _ h => (hd _ ⟨lt_trans (by positivity : 0 < π/4) h.1,h.2.trans_le hβ'⟩).const_sub _
  intro t ht ht'
  obtain ⟨d,h,h'⟩ := hE t ⟨ht.1,ht.2.trans_le hβ'⟩ ht' (hh t ht)
  rw [hc] at h'
  exact ⟨d,h,by linarith only [h']⟩

theorem ParallelLaw.small (H : ParallelLaw) (D : Directions X p V)
    (hf : High X p V r (perimeter V (π/4))) : Nonempty (SmallData X p V r) := by
  have hn : ∀ v ∈ V, ‖v‖ = 1 := fun v hv => (D.2 v hv).1
  refine ⟨⟨_,H.connected.iso hn (by positivity) le_rfl,hf,?_⟩⟩
  rcases (area_top V (π/4)).eq_or_lt with he|he
  · simp [full_perimeter he,he,circle]
  obtain ⟨L,hd,hl⟩ := H.connected.derivative hn (by positivity)
    (by linarith [pi_pos]) he
  rwa [perimeter,hd.deriv]

theorem ParallelLaw.ordinary (H : ParallelLaw) (D : Directions X p V)
    (hc : (pieces V (π/4)).card = 1) (hf : High X p V r (perimeter V (π/4))) :
    OneShape X p V r :=
  ⟨H.connected.iso (fun _ h => (D.2 _ h).1) (by unfold theta; positivity) le_rfl,
    fun _ => H.small D hf,fun hu => H.compare D (by exact_mod_cast hc) (.inr ⟨rfl,hu⟩) hf⟩

end Liu.Link.Layers

/-! ## FinalCriterion — Remaining geometry for Theorem B after the ordinary edge bound and local numerical tests -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Two Graph
open Liu.Checks (Group Verified edges)
variable {X V T : Finset Space} {p : Space} {r s m z a d : ℝ} {k i j n : ℕ}

/-- Both flux bounds and the improved edge count are needed only on the configurations reached by induction. -/
structure BoundaryData (X : Finset Space) (p : Space) (r : ℝ) : Prop where
  direct : 12-kappa X p ≤ 7 → ∀ V, Bridged X p V → Singletons X p V →
    BoundaryFlux X p V r 0.521 (perimeter V angle₀)
  light : 12-kappa X p ≤ 7 → ∀ V, Bridged X p V → ¬ Singletons X p V →
    High X p V r (perimeter V (π/4))
  heavy : 8 ≤ X.card → 7 < 12-kappa X p → 12-kappa X p ≤ 11 →
    High X p (neighbours X p) r (perimeter (neighbours X p) (π/4))
  missing : 8 ≤ X.card → 7 < 12-kappa X p → 12-kappa X p ≤ 11 →
    (pieces (neighbours X p) (π/4)).card = 1 → Refined X p

theorem BoundaryData.toLight (h : BoundaryData X p r) (H : ParallelLaw)
    (hx : UnitSet X) (hp : p ∈ X) (hn : 4 ≤ X.card) (hr : B.Threshold X.card r)
    (hm : 12-kappa X p ≤ 7) : LightShape X p r := by
  constructor
  · intro V D hs
    exact H.direct (B.threshold_above_star (by omega) hr).le (B.radius_four hn hr).le
      (fun _ h => (D.dirs.2 _ h).1) (h.direct hm V D hs)
  · intro V D hs hc
    exact ⟨HullGraph.sparse hx hp (Finset.Subset.refl _),
      H.ordinary D.dirs hc (h.light hm V D hs)⟩
  intro V D hs hc
  refine ⟨H.compare D.dirs (by exact_mod_cast hc) (.inl rfl) (h.light hm V D hs),?_⟩
  intro S _ _ _
  have ht : block X p V S ⊆ weighted X p := filter_subset ..
  refine ⟨HullGraph.sparse hx hp ht,H.connected.iso ?_ (by unfold theta; positivity)
    (by linarith [pi_pos])⟩
  intro v hv
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  exact ray_unit (ht hq)

theorem BoundaryData.toHeavy (h : BoundaryData X p r) (H : ParallelLaw)
    (hx : UnitSet X) (hp : p ∈ X) (hn : 8 ≤ X.card) (hl : 7 < 12-kappa X p)
    (hu : 12-kappa X p ≤ 11) : HeavyShape X p r := by
  have D := true_directions hx hp
  have hf := h.heavy hn hl hu
  refine ⟨HullGraph.sparse hx hp (Finset.Subset.refl _),
    fun hc => ⟨h.missing hn hl hu hc,H.ordinary D hc hf⟩,fun _ => ⟨?_,H.small D hf⟩⟩
  intro A ha _
  exact H.connected.iso (fun _ hv => (D.2 _ (ha hv)).1) (by unfold theta; positivity)
    (by linarith [pi_pos])

end Liu.Link.Layers

namespace Liu.Link
open Oler Oler.Local MeasureTheory Real Metric Layers

def BoundaryCriterion : Prop :=
  ∀ (X : Finset Space), UnitSet X → 4 ≤ X.card →
    (∀ p ∈ X, ∀ q ∈ X, dist p q < (X.card:ℝ)-1) →
    ∀ r, B.Threshold X.card r → ∀ i ∉ deep X,
      ¬ (closedBall (site X i) R ⊆ parallel X r) → BoundaryData X (site X i) r

theorem BoundaryCriterion.geometry (h : BoundaryCriterion) (H : ParallelLaw) :
    GeometricCriterion := by
  intro X hx hn hd r hr i hi hb
  have d := h X hx hn hd r hr i hi hb
  exact ⟨d.toLight H hx (site_mem i) hn hr,d.toHeavy H hx (site_mem i)⟩

theorem sausage_of_boundary (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (H : ParallelLaw) (h : BoundaryCriterion) {X : Finset Space} (hx : UnitSet X)
    (hne : X.Nonempty) {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/√2 < volume.real (parallel X r) :=
  sausage_of_geometry hw hs (h.geometry H) hx hne hr

end Liu.Link
