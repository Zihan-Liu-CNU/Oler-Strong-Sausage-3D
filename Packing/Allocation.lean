module

public import Packing.Windows
public import Oler.Compensation
public import Oler.ReflectedMesh

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise Topology RealInnerProductSpace

/-! ## Compensation — Point masses, uncovered volume and exposed area in Lemma 3.1 -/
namespace Liu.Fold.Reflected
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Oler.Edge

variable (a : HalfPacking) {p q : Point} {F : Set Space}

def massAt (v : Space) (x : ℝ) : Measure Space := ENNReal.ofReal x • Measure.dirac v

def ξ (p : Point) : Measure Space :=
  massAt (loc p) (directDef a.S a.G p) +
    (∑ q ∈ a.G, massAt (loc (mirror q)) (Oler.diff p q)) +
    ENNReal.ofReal rho • volume.restrict (omittedBall p \ covered a.Y) +
    ENNReal.ofReal tau • (surface a.Y).restrict (omittedBall p)

instance mass_finite (v : Space) (x : ℝ) : IsFiniteMeasure (massAt v x) := by
  constructor
  simp [massAt,ENNReal.ofReal_lt_top]

theorem finite_sum {α : Type} (s : Finset α) (g : α → Measure Space)
    [∀ i, IsFiniteMeasure (g i)] : IsFiniteMeasure (∑ i ∈ s, g i) := by
  constructor
  rw [_root_.sum_apply]
  exact lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _))

theorem eval_sum {α : Type} (s : Finset α) (g : α → Measure Space)
    [∀ i, IsFiniteMeasure (g i)] (F : Set Space) :
    (∑ i ∈ s, g i).real F = ∑ i ∈ s, (g i).real F := by
  simp only [measureReal_def,_root_.sum_apply,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]

instance finite_vol (p : Point) : IsFiniteMeasure (volume.restrict (omittedBall p \ covered a.Y)) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top⟩

local instance scaled (x : ℝ) (μ : Measure Space) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal x • μ) := by
  constructor
  rw [_root_.smul_apply,smul_eq_mul]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))

instance finite_xi (p : Point) : IsFiniteMeasure (ξ a p) := by
  have := Rays.covered_finite a.Y
  have := finite_sum a.G (fun q => massAt (loc (mirror q)) (Oler.diff p q))
  unfold ξ
  infer_instance

theorem mass_eval (v : Space) {x : ℝ} (hx : 0 ≤ x) (hf : MeasurableSet F) :
    (massAt v x).real F = x * atom v F := by
  rw [massAt,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hx,atom,
    Measure.toSignedMeasure_apply_measurable hf]

theorem evaluate (hw : WeightedKissing) (hp : p ∈ a.S) (hf : MeasurableSet F) :
    (ξ a p).real F = b*kappa a.Y (loc p)*atom (loc p) F +
      (∑ q ∈ a.G, Oler.diff p q*atom (loc (mirror q)) F) +
      rho * volume.real (F ∩ (omittedBall p \ covered a.Y)) +
      tau * (surface a.Y).real (F ∩ omittedBall p) := by
  have := Rays.covered_finite a.Y
  have := finite_sum a.G (fun q => massAt (loc (mirror q)) (Oler.diff p q))
  have he : directDef a.S a.G p = b*kappa a.Y (loc p) := by rw [a.shallow_eq hp]; rfl
  rw [ξ,measureReal_add_apply,measureReal_add_apply,measureReal_add_apply,eval_sum,
    measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,measureReal_restrict_apply hf,
    measureReal_restrict_apply hf,ENNReal.toReal_ofReal (show 0 ≤ rho by linarith [rho_bounds.1]),
    ENNReal.toReal_ofReal (show 0 ≤ tau by linarith [tau_lower]),he,
    mass_eval _ (mul_nonneg (by linarith [b_bounds.1]) (hw _ a.packingY _ (a.shallow_in hp))) hf]
  rw [sum_congr (s₂ := a.G) (f := fun q => (massAt (loc (mirror q)) (Oler.diff p q)).real F)
    rfl (fun q hq => mass_eval _ (diff_nonneg (a.low p hp).1 (a.far q hq)) hf)]

theorem total (hw : WeightedKissing) (hp : p ∈ a.S) :
    charge p.1 ≤ (ξ a p).real Set.univ := by
  have h := Rays.compensation_local a hp (hw _ a.packingY _ (a.shallow_in hp))
  rw [evaluate a hw hp MeasurableSet.univ,a.shallow_eq hp]
  simp only [atom_total,mul_one,Set.univ_inter,Oler.diff,← mul_sum,sum_sub_distrib]
  unfold charge
  unfold contact reflected Rays.energy at h
  unfold originals reflected
  linarith only [h]

theorem height (hp : p ∈ a.S) : dist (loc (mirror p)) (loc p) < 1 := by
  rw [dist_eq_norm,loc_dist,d2,mirror]
  obtain ⟨hl,hu⟩ := a.low p hp
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  exact (sqrt_lt' zero_lt_one).mpr (by nlinarith)

theorem copy_close (hp : p ∈ a.S) (hq : q ∈ a.G) (h : Oler.diff p q ≠ 0) :
    dist (loc (mirror q)) (loc p) < 3 := by
  have hh : √(d2 p q) < 63/50 := by
    by_contra! he
    have hz : kiss (√(d2 p q)) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    apply h
    refine (le_antisymm ?_ (diff_nonneg (a.low p hp).1 (a.far q hq)))
    rw [Oler.diff,hz]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [b_bounds.1]) (sub_nonpos.mpr (kiss_nonneg _))
  have he : dist (loc (mirror q)) (loc (mirror p)) = √(d2 p q) := by
    rw [dist_eq_norm,loc_dist,mirror_iso,d2_comm]
  linarith [dist_triangle (loc (mirror q)) (loc (mirror p)) (loc p),height a hp]

theorem carried (hw : WeightedKissing) (hp : p ∈ a.S) : ξ a p (ball (loc p) 3)ᶜ = 0 := by
  let F := (ball (loc p) 3)ᶜ
  have hf : MeasurableSet F := measurableSet_ball.compl
  have he (q) (hq : q ∈ a.G) : Oler.diff p q * atom (loc (mirror q)) F = 0 := by
    by_cases hd : Oler.diff p q = 0
    · rw [hd,zero_mul]
    rw [atom_eval _ hf,ite_eq_right (fun h => h (mem_ball.mpr (copy_close a hp hq hd))),mul_zero]
  have hd : Disjoint F (omittedBall p) := by
    apply Set.disjoint_left.mpr
    intro x hx hv
    apply hx
    rw [mem_ball]
    have hh : dist x (loc (mirror p)) < 1/2 := hv
    linarith [height a hp,dist_triangle x (loc (mirror p)) (loc p)]
  have hz : Disjoint F (omittedBall p \ covered a.Y) := hd.mono_right Set.sdiff_subset
  have h₀ : (ξ a p).real F = 0 := by
    rw [evaluate a hw hp hf,sum_eq_zero he,atom_eval _ hf,
      ite_eq_right (show loc p ∉ F from fun h => h (mem_ball_self (by norm_num))),
      Set.disjoint_iff_inter_eq_empty.mp hd,Set.disjoint_iff_inter_eq_empty.mp hz]
    simp
  exact (ENNReal.toReal_eq_zero_iff _ |>.mp h₀).resolve_right (measure_ne_top _ _)

end Liu.Fold.Reflected

/-! ## Allocation — Simultaneous allocation in Lemma 3.1 and the integral estimate after transport -/
namespace Liu.Fold.Reflected
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Oler.Edge

variable (a : HalfPacking) {F : Set Space} {n : ℕ}

theorem disjoint : (a.S : Set Point).PairwiseDisjoint omittedBall := by
  intro p hp q hq hne
  have h₁ : 1 ≤ ‖loc (mirror p)-loc (mirror q)‖^2 := by
    rw [loc_sq,mirror_iso]; exact a.pack hp hq hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h := dist_triangle (loc (mirror p)) x (loc (mirror q))
  rw [dist_comm _ x,dist_eq_norm (loc _) (loc _)] at h
  have h₂ : dist x (loc (mirror p)) < 1/2 := hx
  have h₃ : dist x (loc (mirror q)) < 1/2 := hy
  nlinarith [norm_nonneg (loc (mirror p)-loc (mirror q))]

theorem sum_balls (μ : Measure Space) (hf : MeasurableSet F) (hb : μ F ≠ ⊤) :
    ∑ p ∈ a.S, μ.real (F ∩ omittedBall p) ≤ μ.real F := by
  have hd : (a.S : Set Point).PairwiseDisjoint (fun p => F ∩ omittedBall p) :=
    fun _ hp _ hq he => (disjoint a hp hq he).mono Set.inter_subset_right Set.inter_subset_right
  rw [← measureReal_biUnion_finset hd (fun _ _ => hf.inter measurableSet_ball)
    (fun _ _ => measure_ne_top_of_subset Set.inter_subset_left hb)]
  exact measureReal_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left) hb

theorem atom_sum (hw : WeightedKissing) (hf : MeasurableSet F) :
    (∑ p ∈ a.S, b*kappa a.Y (loc p)*atom (loc p) F) +
    (∑ p ∈ a.S, ∑ q ∈ a.G, Oler.diff p q*atom (loc (mirror q)) F) ≤
      ∑ v ∈ a.Y, b*kappa a.Y v * atom v F := by
  rw [a.expand,sum_comm (s := a.S) (t := a.G)]
  refine add_le_add (le_add_of_nonneg_right (sum_nonneg fun q hq =>
    mul_nonneg (mul_nonneg (by linarith [b_bounds.1]) (hw _ a.packingY _ (a.deep_in hq)))
      (atom_nonneg _ hf))) ?_
  refine sum_le_sum fun q hq => ?_
  rw [← sum_mul,← pairing a.S a.G q,a.copy_eq hq]
  apply mul_le_mul_of_nonneg_right _ (atom_nonneg _ hf)
  have h := hw _ a.packingY _ (a.deep_in hq)
  rw [a.deep_eq hq] at h
  unfold copyDef deepDef
  exact sub_le_self _ (mul_nonneg (by linarith [b_bounds.1]) h)

theorem local_bound (hw : WeightedKissing) (m : Mesh a.Y n) (law : m.Laws)
    (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    (∑ p ∈ a.S, ξ a p).real F ≤ (m.Delta law).real F := by
  have := Rays.covered_finite a.Y
  rw [eval_sum,sum_congr (s₂ := a.S) rfl (fun p hp => evaluate a hw hp hf)]
  simp only [sum_add_distrib,← mul_sum]
  refine le_trans ?_ (m.dominates law hf hb)
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left
    (sum_balls a _ hf (measure_ne_top _ _)) (by linarith [tau_lower]))
  · simpa only [← mul_sum] using atom_sum a hw hf
  · have h := sum_balls a (volume.restrict (covered a.Y)ᶜ) hf
      (ne_top_of_le_ne_top hb (Measure.restrict_le_self _))
    have h₀ (p : Point) : MeasurableSet (F ∩ omittedBall p) := hf.inter measurableSet_ball
    simp only [measureReal_restrict_apply hf,measureReal_restrict_apply (h₀ _),Set.inter_assoc] at h
    exact mul_le_mul_of_nonneg_left h (by linarith [rho_bounds.1])

theorem dominated (hw : WeightedKissing) (m : Mesh a.Y n) (law : m.Laws) :
    (∑ p ∈ a.S, ξ a p) ≤ m.Delta law := by
  apply Measure.le_iff.mpr
  intro F hf
  let U := ⋃ p ∈ a.S, ball (loc p) 3
  have hun : volume U ≠ ⊤ := (measure_biUnion_lt_top a.S.finite_toSet
    (fun _ _ => measure_ball_lt_top)).ne
  have hu : MeasurableSet U := (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).measurableSet
  have hz : (∑ p ∈ a.S, ξ a p) Uᶜ = 0 := by
    rw [_root_.sum_apply]
    apply sum_eq_zero
    intro p hp
    exact measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_iUnion₂ (s := fun p _ =>
      ball (loc p) 3) p hp)) (carried a hw hp)
  have hb := measure_ne_top_of_subset (show F ∩ U ⊆ U from Set.inter_subset_right) hun
  have := finite_sum a.S (ξ a)
  have he : (∑ p ∈ a.S, ξ a p) (F ∩ U) ≤ m.Delta law (F ∩ U) :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (m.Delta_finite law hb)).mp
      (local_bound a hw m law (hf.inter hu) hb)
  rw [← measure_sdiff_null (s := F) hz,Set.sdiff_compl]
  exact he.trans (measure_mono Set.inter_subset_left)

theorem simultaneous (hw : WeightedKissing) (m : Mesh a.Y n) (law : m.Laws) :
    (∑ p ∈ a.S, ξ a p) ≤ m.Delta law ∧
    ∀ p ∈ a.S, charge p.1 ≤ (ξ a p).real Set.univ ∧ ξ a p (ball (loc p) 3)ᶜ = 0 :=
  ⟨dominated a hw m law,fun _ hp => ⟨total a hw hp,carried a hw hp⟩⟩

end Liu.Fold.Reflected

namespace Liu.Fold
open Oler MeasureTheory Finset Metric

/-- Transport must preserve total mass, simultaneous domination and the support radius. -/
theorem test_weights {α : Type} (I : Finset α) (ν : α → Measure Space)
    [∀ i, IsFiniteMeasure (ν i)] {μ : Measure Space} (sub : (∑ i ∈ I, ν i) ≤ μ)
    (a u : α → ℝ) (f : Space → ℝ) (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f)
    (mass : ∀ i ∈ I, a i ≤ (ν i).real Set.univ)
    (hu : ∀ i ∈ I, 0 ≤ u i) (test : ∀ i ∈ I, ∀ᵐ x ∂ν i, u i ≤ f x) :
    ∑ i ∈ I, u i * a i ≤ ∫ x, f x ∂μ := by
  have h (i) (hi : i ∈ I) : Integrable f (ν i) :=
    hf.mono_measure ((single_le_sum (f := ν) (fun _ _ => bot_le) hi).trans sub)
  apply le_trans _ (integral_mono_measure sub hn hf)
  rw [integral_finsetSum_measure h]
  refine sum_le_sum fun i hi => ?_
  refine le_trans ?_ (integral_mono_ae (integrable_const (u i)) (h i hi) (test i hi))
  rw [integral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (mass i hi) (hu i hi)
end Liu.Fold
