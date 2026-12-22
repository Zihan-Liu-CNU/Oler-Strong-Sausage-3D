module

public import Packing.WallRooms

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology

/-! ## WallShare — Piece masses proportional to volume fractions including zero volume -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


def fraction (Y V : Finset Space) (k : Key) :=
  volume.real (body Y k ∩ hull V) / volume.real (body Y k)

theorem fraction_nn (Y V : Finset Space) (k : Key) : 0 ≤ fraction Y V k :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem power_finite (hk : Valid Y k) : volume (body Y k) ≠ ⊤ :=
  measure_ne_top_of_subset hk.subset (covered_compact Y).measure_lt_top.ne

theorem site_score (hy : UnitSet Y) (hk : Valid Y ({p},none)) (hp : p ∈ Y) :
    score Y ({p},none) = tau*(surface Y).real (skin {p}) := by
  rw [score,sum_singleton,co_local Y _ hk,omega_one hy hp]
  simp
  exact one_score hy hp

theorem proportional (hy : UnitSet Y) (hs : V ⊆ Y) (hw : Walled Y V)
    (hk : Valid Y k) (hv : k.1 ⊆ V) :
    sectorMass Y V k = fraction Y V k * score Y k := by
  by_cases h₀ : volume.real (body Y k) = 0
  · have he : body Y k ∩ hull V =ᵐ[volume] ∅ := ae_eq_empty.mpr
      (measure_mono_null Set.inter_subset_left ((measureReal_eq_zero_iff (power_finite hk)).mp h₀))
    simp [sectorMass,measureReal_congr he,void_coef hy hk hv he,fraction,h₀]
  unfold fraction
  by_cases hn : 3 ≤ k.1.card
  · rcases uncut hy hw hk hn with he|he
    · have he' : (∑ p ∈ V, sectorCoef Y V k p) = ∑ p ∈ k.1, co Y k p := by
        rw [sum_congr rfl fun p _ => whole_coef hy hk hv hs he p]
        exact (sum_subset hv fun p _ h => co_zero Y h).symm
      rw [sectorMass,he',measureReal_congr he,div_self h₀,one_mul,score]
    simp [sectorMass,measureReal_congr he,void_coef hy hk hv he]
  have hpos := card_pos.mpr hk.data.2.1
  rcases (show k.1.card = 1 ∨ k.1.card = 2 by omega) with hc|hc
  · obtain ⟨p,he⟩ := card_eq_one.mp hc
    have hp : p ∈ V := hv (by simp [he])
    have hp' := hs hp
    have he' := hk.single he
    subst k
    rw [site_mass hy hp' hp hw,site_score hy hk hp',div_mul_eq_mul_div,eq_div_iff h₀]
    change _ * volume.real (region Y {p}) = volume.real (region Y {p} ∩ hull V) * _
    rw [one_volume hy hp',cut_volume hy hp' hw]
    ring
  obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hc
  have he' : k = two p q := by
    rcases k with ⟨s,_|w⟩
    · exact congrArg (fun t => (t,none)) he
    have h₁ : 3 ≤ s.card := (Cell.data hk).2.1
    exact (hn h₁).elim
  have hp : p ∈ V := hv (by simp [he])
  have hq : q ∈ V := hv (by simp [he])
  subst k
  obtain ⟨c,_,he₁,he₂⟩ := pair_mass hy hs hw hp hq hpq hk
  rw [he₁,mul_div_cancel_right₀ _ h₀,he₂]

end Liu.Fold.Chamber

/-! ## WallAllocation — Allocation among model chambers in one cell by clipping the exposed surface -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


namespace Split
variable {I : Finset (Finset Space)}

theorem allocation (hy : UnitSet Y) (hi : I ⊆ modelRooms Y) (hk : Valid Y k) :
    ∑ V ∈ I, fraction Y V k ≤ 1 := by
  unfold fraction
  rw [← Finset.sum_div]
  by_cases hz : volume.real (body Y k) = 0
  · simp [hz]
  rw [div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)),one_mul]
  rw [← measureReal_biUnion_finset₀ _ _ (fun V _ => measure_ne_top_of_subset
    Set.inter_subset_right (hull_finite V))]
  · apply measureReal_mono _ (power_finite hk)
    exact Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
  · exact fun _ hv _ ht hn => (room_disjoint hy (hi hv) (hi ht) hn).mono
      Set.inter_subset_right Set.inter_subset_right
  exact fun _ _ => ((body_measurable hy k).inter (hull_meas _)).nullMeasurableSet

theorem off_label (hy : UnitSet Y) (hv : V ∈ modelRooms Y) (hk : Valid Y k)
    (hn : ¬ k.1 ⊆ V) : fraction Y V k = 0 := by
  obtain ⟨hs,⟨D⟩,hw,_⟩ := room_data hv
  have he : body Y k ∩ hull V =ᵐ[volume] ∅ := by
    filter_upwards [D.labels hy hs hw hk] with x hx
    exact iff_of_false (fun h => hn (hx h.1 h.2)) (Set.notMem_empty _)
  simp [fraction,measureReal_congr he]

open Oler.Rays

theorem skin_fraction (hy : UnitSet Y) (hv : V ∈ modelRooms Y) (hk : Valid Y k) :
    (surface Y).real (interior (hull V) ∩ skin k.1) =
      fraction Y V k * (surface Y).real (skin k.1) := by
  by_cases he : ∃ p, k.1 = {p}
  · obtain ⟨p,he⟩ := he
    have hp := hk.data.1 (show p ∈ k.1 by rw [he];simp)
    have hw := (room_data hv).2.2.1
    have ht : directionsIn Y p (interior (hull V)) = directionsIn Y p (hull V) := by
      ext x
      refine ⟨fun h => ⟨h.1,show onSphere p R x ∈ hull V from interior_subset h.2⟩,fun h => ⟨h.1,?_⟩⟩
      have hz : onSphere p R x ∈ clear Y p := by
        rw [← sky_image];exact Set.mem_image_of_mem _ h.1
      by_contra hn
      obtain ⟨S,hs,hm⟩ := hw _ ⟨subset_closure h.2,hn⟩
      exact free_iff.mp (clear_free hy hz) S hs hm
    have h₁ := hk.single he
    subst k
    rw [Set.inter_comm,skin_single,angular_piece hp isOpen_interior.measurableSet,ht,
      ← angular_piece hp (hull_meas V),fraction]
    change _ = volume.real (region Y {p} ∩ hull V) / volume.real (region Y {p}) * _
    rw [cut_volume hy hp hw,one_volume hy hp,skin_single]
    by_cases hz : (surface Y).real (sphere p R) = 0
    · let := covered_finite Y
      have hl : (surface Y).real (sphere p R ∩ hull V) ≤ (surface Y).real (sphere p R) :=
        measureReal_mono Set.inter_subset_left
      have hh := le_antisymm (hl.trans_eq hz) measureReal_nonneg
      simp [hh]
    have hr := Rpos
    field_simp
  simp [skin_empty (not_exists.mp he)]

end Split
end Liu.Fold.Chamber

/-! ## WallLoss — Nonnegative measures for exposed surfaces, cell marks and gaps inside a model chamber -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


namespace Split
open scoped ENNReal
variable {F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y)
open Oler.Rays
variable (hl : (mesh Y hy).Laws)

def gap (Y V : Finset Space) := hull V \ covered Y
theorem gap_ne (Y V : Finset Space) : volume (gap Y V) ≠ ⊤ :=
  measure_ne_top_of_subset Set.sdiff_subset (hull_finite V)

def signed (V : Finset Space) : SM :=
  let := covered_finite Y
  tau • boundedPart (surface Y) (interior (hull V)) (measure_ne_top _ _) +
    (∑ i, (fraction Y V (idx Y i) * (mesh Y hy).bonus i Set.univ) • atom ((mesh Y hy).mark i)) +
    rho • boundedPart volume (gap Y V) (gap_ne Y V)

theorem eval_signed (V : Finset Space) (hf : MeasurableSet F) :
    signed hy V F = tau*(surface Y).real (F ∩ interior (hull V)) +
      (∑ i, fraction Y V (idx Y i) * (mesh Y hy).bonus i F) +
      rho*volume.real (F ∩ gap Y V) := by
  simp only [signed,add_apply,smul_apply,smul_eq_mul,part_apply hf,sums]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  simp only [Mesh.bonus,atom_total,mul_one]
  split <;> ring

include hl in
theorem nonneg (V : Finset Space) : 0 ≤ signed hy V := by
  refine VectorMeasure.le_iff.mpr fun F hf => ?_
  rw [zero_apply,eval_signed hy V hf]
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith [tau_lower]) measureReal_nonneg)
    (sum_nonneg fun i _ => mul_nonneg (fraction_nn ..) ((mesh Y hy).bonus_nonneg hl i hf)))
      (mul_nonneg (by linarith [rho_bounds.1]) measureReal_nonneg)

def loss (V : Finset Space) := positive (signed hy V) (nonneg hy hl V)

instance loss_finite (V : Finset Space) : IsFiniteMeasure (loss hy hl V) := positive_finite

theorem eval (V : Finset Space) (hf : MeasurableSet F) :
    (loss hy hl V).real F = tau*(surface Y).real (F ∩ interior (hull V)) +
      (∑ i, fraction Y V (idx Y i) * (mesh Y hy).bonus i F) +
      rho*volume.real (F ∩ gap Y V) :=
  (show (loss hy hl V).real F = signed hy V F from positive_eval hf).trans (eval_signed hy V hf)

theorem radius (hv : V ∈ modelRooms Y) : ∀ᵐ x ∂loss hy hl V, dist x (avg V) ≤ 2 := by
  obtain ⟨hs,⟨D⟩,hw,_⟩ := room_data hv
  let B := closedBall (avg V) 2
  have hb : MeasurableSet B := measurableSet_closedBall
  have hh : hull V ⊆ B := convexHull_min
    (fun _ hp => mem_closedBall.mpr (by linarith [D.center hp])) (convex_closedBall ..)
  have h₁ : Bᶜ ∩ interior (hull V) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => h.1 (hh (interior_subset h.2))
  have h₂ : Bᶜ ∩ gap Y V = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h.1 (hh h.2.1)
  have hz : (loss hy hl V).real Bᶜ = 0 := by
    rw [eval hy hl V hb.compl,h₁,h₂,measureReal_empty,measureReal_empty,mul_zero,mul_zero,
      add_zero,zero_add]
    refine sum_eq_zero fun i _ => ?_
    have hk := idx_valid hy i
    by_cases he : (idx Y i).1 ⊆ V
    · obtain ⟨p,hp⟩ := hk.data.2.1
      have hm : (mesh Y hy).mark i ∉ Bᶜ := fun h => h (D.near (he hp) ((dist_comm ..).trans_le (hk.near hp)))
      simp [Mesh.bonus,atom_eval _ hb.compl,hm]
    rw [off_label hy hv hk he,zero_mul]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz

end Split
end Liu.Fold.Chamber

/-! ## WallTotal — Recovering geometric chamber mass from power diagram measures -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


namespace Split
open scoped ENNReal
variable {F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y)
open Oler.Rays
variable (hl : (mesh Y hy).Laws)

theorem patch (hv : V ∈ modelRooms Y) (i : Fin (keys Y).card) :
    (mesh Y hy).exposed.part i (interior (hull V)) = fraction Y V (idx Y i) * (mesh Y hy).area i := by
  rw [Pieces.part,part_apply isOpen_interior.measurableSet,area_eq]
  exact skin_fraction hy hv (idx_valid hy i)

theorem account (hv : V ∈ modelRooms Y) (i : Fin (keys Y).card) :
    tau*(mesh Y hy).exposed.part i (interior (hull V)) +
      fraction Y V (idx Y i) * (mesh Y hy).bonus i Set.univ =
      fraction Y V (idx Y i) * score Y (idx Y i) := by
  rw [patch hy hv,Mesh.bonus,atom_total,mul_one]
  by_cases he : (idx Y i).1 ⊆ V
  · obtain ⟨_,⟨D⟩,_⟩ := room_data hv
    have hh : ¬ ((mesh Y hy).crit i).Nonempty := D.no_critical _ he
    rw [ite_eq_right hh,score_eq];ring
  rw [off_label hy hv (idx_valid hy i) he];ring

theorem total (hv : V ∈ modelRooms Y) :
    (loss hy hl V).real Set.univ = actualMass V := by
  obtain ⟨hs,⟨D⟩,hw,_⟩ := room_data hv
  have he : (∑ k ∈ chamberKeys Y V, sectorMass Y V k) =
      ∑ k ∈ keys Y, fraction Y V k * score Y k := by
    refine Eq.trans (sum_congr rfl fun k hk => proportional hy hs hw
      ((mem_keys hy).mp (mem_filter.mp hk).1) (mem_filter.mp hk).2) ?_
    refine sum_subset (filter_subset ..) fun k hk hn => ?_
    rw [off_label hy hv ((mem_keys hy).mp hk) (fun h => hn (mem_filter.mpr ⟨hk,h⟩)),zero_mul]
  have ht := (mesh Y hy).exposed.additivity (show MeasurableSet (interior (hull V)) from
    isOpen_interior.measurableSet)
  rw [Set.inter_univ] at ht
  rw [eval hy hl V MeasurableSet.univ,Set.univ_inter,Set.univ_inter,← ht,mul_sum,
    ← sum_add_distrib,sum_congr rfl (fun i _ => account hy hv i),sum_idx Y
    (fun k => fraction Y V k * score Y k),D.geometric_mass hy hs hw,he,add_comm]
  rfl

end Split
end Liu.Fold.Chamber

/-! ## WallBound — Disjoint accounting of area, marks and gaps across selected chambers -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


namespace Split
open scoped ENNReal
variable {F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y)
open Oler.Rays
variable (hl : (mesh Y hy).Laws)

def moved (I : Finset (Finset Space)) := ∑ V ∈ I, loss hy hl V

instance moved_finite (I : Finset (Finset Space)) : IsFiniteMeasure (moved hy hl I) :=
  Reflected.finite_sum I (loss hy hl)

include hy in
theorem gaps (hi : I ⊆ modelRooms Y) (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    ∑ V ∈ I, volume.real (F ∩ gap Y V) ≤ volume.real (F \ covered Y) := by
  rw [← measureReal_biUnion_finset₀ _ _ (fun _ _ => measure_ne_top_of_subset
    Set.inter_subset_left hb)]
  · apply measureReal_mono _ (measure_ne_top_of_subset Set.sdiff_subset hb)
    intro x hx
    obtain ⟨V,_,hF,hx⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨hF,hx.2⟩
  · exact fun _ hv _ ht hn => (room_disjoint hy (hi hv) (hi ht) hn).mono
      (fun _ h => h.2.1) (fun _ h => h.2.1)
  exact fun V _ => (hf.inter ((hull_meas V).diff (covered_compact Y).measurableSet)).nullMeasurableSet

include hy in
theorem areas (hi : I ⊆ modelRooms Y) (hf : MeasurableSet F) :
    ∑ V ∈ I, (surface Y).real (F ∩ interior (hull V)) ≤ (surface Y).real F := by
  let := covered_finite Y
  rw [← measureReal_biUnion_finset₀ _ _ (fun _ _ => measure_ne_top _ _)]
  · exact measureReal_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  · exact fun _ hv _ ht hn => ((interiors hy (hi hv) (hi ht) hn).mono
      Set.inter_subset_right Set.inter_subset_right).aedisjoint
  exact fun _ _ => (hf.inter isOpen_interior.measurableSet).nullMeasurableSet

include hl in
theorem bonuses (hi : I ⊆ modelRooms Y) (hf : MeasurableSet F) :
    (∑ V ∈ I, ∑ i, fraction Y V (idx Y i) * (mesh Y hy).bonus i F) ≤ ∑ i, (mesh Y hy).bonus i F := by
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left ((mesh Y hy).bonus_nonneg hl i hf) (allocation hy hi (idx_valid hy i))

theorem bound (hi : I ⊆ modelRooms Y) (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    contactLoss Y F + (moved hy hl I).real F ≤ ((mesh Y hy).Delta hl).real F := by
  have he : 0 ≤ ∑ E ∈ (mesh Y hy).edges, (mesh Y hy).cluster E * atom (Mesh.edgeMark E) F :=
    sum_nonneg fun E hE => mul_nonneg (hl.edges E hE) (atom_nonneg _ hf)
  rw [moved,Reflected.eval_sum,(mesh Y hy).Delta_eval hl hf hb,(mesh Y hy).inside_formula hf]
  simp only [eval hy hl _ hf,sum_add_distrib,← mul_sum]
  linarith only [he,bonuses hy hl hi hf,
    mul_le_mul_of_nonneg_left (areas hy hi hf) (show 0 ≤ tau by linarith [tau_lower]),
    mul_le_mul_of_nonneg_left (gaps hy hi hf hb) (show 0 ≤ rho by linarith [rho_bounds.1])]

end Split
end Liu.Fold.Chamber

/-! ## WallRetain — Extraction of selected chambers retaining the kissing deficit in the remainder -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


namespace Split
open scoped ENNReal
variable {F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y)
open Oler.Rays
variable (hl : (mesh Y hy).Laws)

theorem moved_le (hi : I ⊆ modelRooms Y) : moved hy hl I ≤ (mesh Y hy).Delta hl := by
  apply Measure.le_iff.mpr
  intro F hf
  let U := ⋃ V ∈ I, closedBall (avg V) 2
  have hu : MeasurableSet U := MeasurableSet.biUnion I.countable_toSet
    fun _ _ => measurableSet_closedBall
  have hn : volume U ≠ ⊤ := (measure_biUnion_lt_top I.finite_toSet
    (fun _ _ => measure_closedBall_lt_top)).ne
  have hz : moved hy hl I Uᶜ = 0 := by
    rw [moved,_root_.sum_apply]
    refine sum_eq_zero fun V hv => ?_
    have hs : closedBall (avg V) 2 ⊆ U := Set.subset_iUnion₂
      (s := fun V _ => closedBall (avg V) 2) V hv
    exact measure_mono_null (Set.compl_subset_compl.mpr hs) (radius hy hl (hi hv))
  have hb := measure_ne_top_of_subset (show F ∩ U ⊆ U from Set.inter_subset_right) hn
  have hc := bound hy hl hi (hf.inter hu) hb
  have hk := loss_nonneg hl.kissing (hf.inter hu)
  rw [← measure_sdiff_null (s := F) hz,Set.sdiff_compl]
  refine le_trans ?_ (measure_mono (show F ∩ U ⊆ F from Set.inter_subset_left))
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ((mesh Y hy).Delta_finite hl hb)).mp
    ((le_add_of_nonneg_left hk).trans hc)

def rest (I : Finset (Finset Space)) := (mesh Y hy).Delta hl - moved hy hl I
theorem decompose (hi : I ⊆ modelRooms Y) : (mesh Y hy).Delta hl = rest hy hl I + moved hy hl I :=
  (Measure.sub_add_cancel_of_le (moved_le hy hl hi)).symm

theorem rest_finite (I : Finset (Finset Space)) (hb : volume F ≠ ⊤) : rest hy hl I F ≠ ⊤ :=
  ne_top_of_le_ne_top ((mesh Y hy).Delta_finite hl hb) ((show rest hy hl I ≤ (mesh Y hy).Delta hl from Measure.sub_le) F)

theorem rest_eval (hi : I ⊆ modelRooms Y) (hb : volume F ≠ ⊤) :
    ((mesh Y hy).Delta hl).real F = (rest hy hl I).real F + (moved hy hl I).real F := by
  conv_lhs => rw [decompose hy hl hi]
  exact measureReal_add_apply (rest_finite hy hl I hb) (measure_ne_top _ _)

def collapsed (I : Finset (Finset Space)) := ∑ V ∈ I, Relocation.atom (loss hy hl V) (avg V)
def adjusted (I : Finset (Finset Space)) := rest hy hl I + collapsed hy hl I

instance atom_finite (V : Finset Space) : IsFiniteMeasure (Relocation.atom (loss hy hl V) (avg V)) := by
  constructor
  simp [Relocation.atom,smul_apply]

instance collapsed_finite (I : Finset (Finset Space)) : IsFiniteMeasure (collapsed hy hl I) :=
  Reflected.finite_sum I (fun V => Relocation.atom (loss hy hl V) (avg V))

theorem adjusted_eval (I : Finset (Finset Space)) (hb : volume F ≠ ⊤) :
    (adjusted hy hl I).real F = (rest hy hl I).real F + (collapsed hy hl I).real F :=
  measureReal_add_apply (rest_finite hy hl I hb) (measure_ne_top _ _)

theorem keeps_contact (hi : I ⊆ modelRooms Y) (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    (∑ p ∈ Y, b*kappa Y p * atom p F) ≤ (adjusted hy hl I).real F := by
  have h := bound hy hl hi hf hb
  rw [rest_eval hy hl hi hb] at h
  rw [← loss_eval,adjusted_eval hy hl I hb]
  exact (le_of_add_le_add_right h).trans (le_add_of_nonneg_right measureReal_nonneg)

open Oler.Edge Reflected
theorem simultaneous (a : HalfPacking) (hw : WeightedKissing) (hy : UnitSet a.Y)
    (hl : (mesh a.Y hy).Laws) (hi : I ⊆ modelRooms a.Y) :
    ∃ f : Point → Measure Space, (∑ p ∈ a.S, f p) ≤ adjusted hy hl I ∧
      ∀ p ∈ a.S, IsFiniteMeasure (f p) ∧ (f p).real Set.univ = (ξ a p).real Set.univ ∧
        charge p.1 ≤ (f p).real Set.univ ∧ ∀ᵐ y ∂f p, dist (loc p) y ≤ 5 :=
  relocated_all a hw (mesh a.Y hy) hl I (loss hy hl) avg (rest hy hl I)
    (decompose hy hl hi) fun _ hv => radius hy hl (hi hv)

end Split
end Liu.Fold.Chamber

/-! ## WallFragment — Cellwise signed measures of zero mass from clipped volumes and spherical patches -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


namespace Split
open scoped ENNReal
variable {F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y)
open Oler.Rays
variable (hl : (mesh Y hy).Laws)

def core (Y V : Finset Space) (k : Key) : SM :=
  (∑ p ∈ V, sectorCoef Y V k p • atom p) -
    rho • boundedPart volume (body Y k ∩ hull V)
      (measure_ne_top_of_subset Set.inter_subset_right (hull_finite V))

theorem core_eval (Y V : Finset Space) (k : Key) (hf : MeasurableSet F) :
    core Y V k F = (∑ p ∈ V, sectorCoef Y V k p * atom p F) -
      rho*volume.real (F ∩ (body Y k ∩ hull V)) := by
  simp only [core,sub_apply,sums,smul_apply,smul_eq_mul,part_apply hf]

def patchPart (Y V : Finset Space) (k : Key) : SM :=
  let := covered_finite Y
  boundedPart (surface Y) (interior (hull V) ∩ skin k.1) (measure_ne_top _ _)

theorem patch_eval (V : Finset Space) (i : Fin (keys Y).card) (hf : MeasurableSet F) :
    patchPart Y V (idx Y i) F = (mesh Y hy).exposed.part i (F ∩ interior (hull V)) := by
  rw [patchPart,part_apply hf,Pieces.part,part_apply (hf.inter isOpen_interior.measurableSet),
    Set.inter_assoc]
  rfl

def fragment (V : Finset Space) (i : Fin (keys Y).card) : SM :=
  (if (idx Y i).1 ⊆ V then core Y V (idx Y i) else 0) +
    tau • patchPart Y V (idx Y i) +
    (fraction Y V (idx Y i) * (mesh Y hy).bonus i Set.univ) • atom ((mesh Y hy).mark i)

theorem fragment_eval (V : Finset Space) (i : Fin (keys Y).card) (hf : MeasurableSet F) :
    fragment hy V i F =
      (if (idx Y i).1 ⊆ V then core Y V (idx Y i) F else 0) +
        tau*(mesh Y hy).exposed.part i (F ∩ interior (hull V)) +
        fraction Y V (idx Y i) * (mesh Y hy).bonus i F := by
  rw [fragment,add_apply,add_apply,smul_apply,smul_eq_mul,patch_eval hy V i hf,
    smul_apply,smul_eq_mul]
  have hh : (mesh Y hy).bonus i Set.univ * atom ((mesh Y hy).mark i) F = (mesh Y hy).bonus i F := by
    simp only [Mesh.bonus,atom_total,mul_one]
    split <;> ring
  rw [mul_assoc,hh]
  split <;> simp

theorem fragment_zero (hv : V ∈ modelRooms Y) (i : Fin (keys Y).card) :
    fragment hy V i Set.univ = 0 := by
  rw [fragment_eval hy V i MeasurableSet.univ,Set.univ_inter,add_assoc,account hy hv]
  split_ifs with he
  · obtain ⟨hs,⟨D⟩,hw,_⟩ := room_data hv
    rw [← proportional hy hs hw (idx_valid hy i) he,core_eval Y V _ MeasurableSet.univ,sectorMass]
    simp only [Set.univ_inter,atom_total,mul_one]
    ring
  rw [off_label hy hv (idx_valid hy i) he,zero_mul,add_zero]

def residual (I : Finset (Finset Space)) (i : Fin (keys Y).card) : SM :=
  (mesh Y hy).nuCell i - ∑ V ∈ I, fragment hy V i

theorem residual_zero (hi : I ⊆ modelRooms Y) (i : Fin (keys Y).card) :
    residual hy I i Set.univ = 0 := by
  rw [residual,sub_apply,Mesh.cell_zero,sums,sum_eq_zero (fun _ hv => fragment_zero hy (hi hv) i),
    sub_zero]

end Split
end Liu.Fold.Chamber

/-! ## WallIdentity — Assembling cell terms into geometric chamber terms -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


namespace Split
open scoped ENNReal
variable {F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y)
open Oler.Rays
variable (hl : (mesh Y hy).Laws)

include hy in
theorem volume_cut (hv : V ∈ modelRooms Y) (hf : MeasurableSet F) :
    ∑ k ∈ chamberKeys Y V, volume.real (F ∩ (body Y k ∩ hull V)) =
      volume.real (F ∩ (hull V ∩ covered Y)) := by
  obtain ⟨hs,⟨D⟩,hw,_⟩ := room_data hv
  have he : (⋃ k ∈ chamberKeys Y V, F ∩ (body Y k ∩ hull V)) =ᵐ[volume]
      F ∩ (hull V ∩ covered Y) := by
    filter_upwards [D.tile hy hs hw] with x hx
    rw [Set.mem_iUnion₂,Set.mem_inter_iff,← hx,Set.mem_iUnion₂]
    exact ⟨by rintro ⟨k,hk,hf',h⟩;exact ⟨hf',k,hk,h⟩,
      by rintro ⟨hf',k,hk,h⟩;exact ⟨k,hk,hf',h⟩⟩
  rw [← measureReal_congr he]
  symm
  apply measureReal_biUnion_finset₀
  · intro i hi j hj hn
    exact (((mem_keys hy).mp (mem_filter.mp hi).1).disjoint
      ((mem_keys hy).mp (mem_filter.mp hj).1) hy hn).mono
        (fun _ h => h.2.1) (fun _ h => h.2.1)
  · exact fun k _ => (hf.inter ((body_measurable hy k).inter (hull_meas _))).nullMeasurableSet
  exact fun _ _ => measure_ne_top_of_subset (fun _ h => h.2.2) (hull_finite V)

include hy in
theorem core_sum (hv : V ∈ modelRooms Y) (hf : MeasurableSet F) :
    (∑ k ∈ chamberKeys Y V, core Y V k F) =
      (∑ p ∈ V, actualCoef V p * atom p F) - rho*volume.real (F ∩ (hull V ∩ covered Y)) := by
  obtain ⟨hs,⟨D⟩,hw,_⟩ := room_data hv
  simp only [core_eval Y V _ hf,sum_sub_distrib,← mul_sum]
  rw [volume_cut hy hv hf,sum_comm]
  congr 1
  exact sum_congr rfl fun p hp => by rw [← sum_mul,D.coeff_sum hy hs hw hp]

theorem change (hv : V ∈ modelRooms Y) (hf : MeasurableSet F) :
    Tet.term V F + (loss hy hl V).real F =
      (∑ i, fragment hy V i F) + (Relocation.atom (loss hy hl V) (avg V)).real F := by
  have he : (Relocation.atom (loss hy hl V) (avg V)).real F = actualMass V * atom (avg V) F := by
    rw [Relocation.atom,measureReal_ennreal_smul_apply,← total hy hl hv,atom_eval _ hf,
      measureReal_def,Measure.dirac_apply' _ hf]
    split <;> rename_i he <;> simp [measureReal_def,he]
  have hvol : volume.real (F ∩ (hull V ∩ covered Y)) + volume.real (F ∩ gap Y V) =
      volume.real (F ∩ hull V) := by
    rw [← Set.inter_assoc,show F ∩ gap Y V = (F ∩ hull V) \ covered Y by ext;simp [gap,and_assoc]]
    exact measureReal_inter_add_sdiff (covered_compact Y).measurableSet
      (measure_ne_top_of_subset Set.inter_subset_right (hull_finite V))
  have hc : (∑ i, if (idx Y i).1 ⊆ V then core Y V (idx Y i) F else 0) =
      (∑ p ∈ V, actualCoef V p * atom p F) - rho*volume.real (F ∩ (hull V ∩ covered Y)) := by
    rw [sum_idx Y (fun k => if k.1 ⊆ V then core Y V k F else 0),← core_sum hy hv hf,
      chamberKeys,sum_filter]
  have ha := (mesh Y hy).exposed.additivity (hf.inter (show MeasurableSet (interior (hull V)) from
    isOpen_interior.measurableSet))
  rw [Set.inter_univ] at ha
  rw [he,Tet.term,eval hy hl V hf]
  simp only [fragment_eval hy V _ hf,sum_add_distrib,← mul_sum,ha,hc]
  linarith only [congrArg (rho * ·) hvol]

end Split
end Liu.Fold.Chamber

/-! ## WallAssembly — Balance of chamber terms, cell remainders and critical edges on every cut of finite volume -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


namespace Split
open scoped ENNReal
variable {F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y)
open Oler.Rays
variable (hl : (mesh Y hy).Laws)

theorem change_sum (hi : I ⊆ modelRooms Y) (hf : MeasurableSet F) :
    (∑ V ∈ I, Tet.term V F) + (moved hy hl I).real F =
      (∑ V ∈ I, ∑ i, fragment hy V i F) + (collapsed hy hl I).real F := by
  rw [moved,collapsed,Reflected.eval_sum,Reflected.eval_sum,← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ hv => change hy hl (hi hv) hf

theorem balance (hi : I ⊆ modelRooms Y) (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    Oler.Local.count Y F - rho*volume.real F + (adjusted hy hl I).real F =
      (∑ V ∈ I, Tet.term V F) + (∑ i, residual hy I i F) +
      ∑ E ∈ (mesh Y hy).edges, (mesh Y hy).nuEdge E F := by
  have he := (mesh Y hy).balance hl hf hb
  rw [rest_eval hy hl hi hb] at he
  have hh : (∑ i, residual hy I i F) = (∑ i, (mesh Y hy).nuCell i F) -
      ∑ V ∈ I, ∑ i, fragment hy V i F := by
    simp only [residual,sub_apply,sums,sum_sub_distrib]
    rw [sum_comm (s := univ) (t := I)]
  rw [adjusted_eval hy hl I hb,hh]
  linarith only [he,change_sum hy hl hi hf]

/-- Selecting all model chambers removes the need for an externally supplied cell system and labels. -/
theorem all_rooms (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hy : UnitSet Y) (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    Oler.Local.count Y F - rho*volume.real F +
      (adjusted hy (Link.mesh_laws hw hs hy) (modelRooms Y)).real F =
        (∑ V ∈ modelRooms Y, Tet.term V F) + (∑ i, residual hy (modelRooms Y) i F) +
        ∑ E ∈ (mesh Y hy).edges, (mesh Y hy).nuEdge E F :=
  balance hy (Link.mesh_laws hw hs hy) (Finset.Subset.refl _) hf hb

end Split
end Liu.Fold.Chamber

/-! ## WallSupport — Support radii of chamber terms and remainders -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


namespace Split
open scoped ENNReal
variable {F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y)
open Oler.Rays
variable (hl : (mesh Y hy).Laws)

theorem off_vertex (Y V : Finset Space) (k : Key) (hp : p ∉ k.1) :
    sectorCoef Y V k p = 0 := by
  have he (q : Space) : ¬ ({p,q} : Finset Space) ⊆ k.1 := fun h => hp (h (mem_insert_self ..))
  simp [sectorCoef,corner,side,clipped,hp,he]

theorem fragment_local (V : Finset Space) (i : Fin (keys Y).card) (hf : MeasurableSet F) :
    fragment hy V i (F ∩ closedBall ((mesh Y hy).mark i) (32/4)) = fragment hy V i F := by
  let A := closedBall ((mesh Y hy).mark i) (32/4)
  have ha : MeasurableSet A := measurableSet_closedBall
  have hm : (mesh Y hy).mark i ∈ A := mem_closedBall_self (by norm_num)
  have h : closedBall ((mesh Y hy).mark i) (32/8) ⊆ A := closedBall_subset_closedBall (by norm_num)
  have hb : body Y (idx Y i) ∩ hull V ⊆ A :=
    Set.inter_subset_left.trans (((Power.regular hy).bulk i).trans h)
  have hs : interior (hull V) ∩ skin (idx Y i).1 ⊆ A :=
    Set.inter_subset_right.trans (((Power.regular hy).exposed i).trans h)
  have he : core Y V (idx Y i) (F ∩ A) = core Y V (idx Y i) F := by
    rw [core_eval Y V _ (hf.inter ha),core_eval Y V _ hf,Set.inter_assoc,
      Set.inter_eq_self_of_subset_right hb]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ (idx Y i).1
    · have hp' : p ∈ A := mem_closedBall.mpr
        (((idx_valid hy i).near hp).trans (by linarith [Link.Flux.rRange.2]))
      rw [Mesh.atom_local hf ha hp']
    rw [off_vertex Y V _ hp,zero_mul,zero_mul]
  have ht : patchPart Y V (idx Y i) (F ∩ A) = patchPart Y V (idx Y i) F := by
    rw [patchPart,part_apply (hf.inter ha),part_apply hf,Set.inter_assoc,
      Set.inter_eq_self_of_subset_right hs]
  change fragment hy V i (F ∩ A) = _
  simp only [fragment,add_apply,smul_apply,Mesh.atom_local hf ha hm,ht]
  split <;> simp [he]

theorem residual_local (I : Finset (Finset Space)) (i : Fin (keys Y).card) :
    (residual hy I i).restrict (closedBall ((mesh Y hy).mark i) (32/4)) = residual hy I i := by
  apply VectorMeasure.ext
  intro F hf
  have hh := (Power.regular hy).cell_local (by norm_num) i
  have he : (mesh Y hy).nuCell i (F ∩ closedBall ((mesh Y hy).mark i) (32/4)) = (mesh Y hy).nuCell i F := by
    rw [← VectorMeasure.restrict_apply _ measurableSet_closedBall hf,hh]
  rw [VectorMeasure.restrict_apply _ measurableSet_closedBall hf,residual,sub_apply,sub_apply,
    he,sums,sums,sum_congr rfl (fun V _ => fragment_local hy V i hf)]

def geometric (V : Finset Space) : SM :=
  (∑ p ∈ V, actualCoef V p • atom p) - rho • boundedPart volume (hull V) (hull_finite V) +
    actualMass V • atom (avg V)

theorem geometric_eval (V : Finset Space) (hf : MeasurableSet F) : geometric V F = Tet.term V F := by
  simp only [geometric,Tet.term,add_apply,sub_apply,sums,smul_apply,smul_eq_mul,part_apply hf]

theorem geometric_zero (V : Finset Space) : geometric V Set.univ = 0 := by
  simp only [geometric_eval V MeasurableSet.univ,Tet.term,atom_total,mul_one,Set.univ_inter,actualMass]
  ring

theorem geometric_local (D : Model V) :
    (geometric V).restrict (closedBall (avg V) 2) = geometric V := by
  let A := closedBall (avg V) 2
  have ha : MeasurableSet A := measurableSet_closedBall
  have hm : avg V ∈ A := mem_closedBall_self (by norm_num)
  have hp : ∀ p ∈ V, p ∈ A := fun p h => mem_closedBall.mpr (by linarith [D.center h])
  have hh : hull V ⊆ A := convexHull_min (fun p h => hp p h) (convex_closedBall ..)
  apply VectorMeasure.ext
  intro F hf
  rw [VectorMeasure.restrict_apply _ ha hf,geometric_eval V (hf.inter ha),geometric_eval V hf,
    Tet.term,Tet.term,Set.inter_assoc,Set.inter_eq_self_of_subset_right hh,Mesh.atom_local hf ha hm]
  congr 2
  exact sum_congr rfl fun p h => by rw [Mesh.atom_local hf ha (hp p h)]

end Split
end Liu.Fold.Chamber

/-! ## WallMarks — Representing the three local terms as LocalMark -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


namespace Split
open scoped ENNReal
variable {F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y)
open Oler.Rays
variable (hl : (mesh Y hy).Laws)

theorem signs (ν : SM) (z : Space) (r : ℝ)
    (he : ν.restrict (closedBall z r) = ν) :
    (∀ᵐ x ∂Raw.positive ν, dist x z ≤ r) ∧ (∀ᵐ x ∂Raw.negative ν, dist x z ≤ r) := by
  let A := (closedBall z r)ᶜ
  have ha : MeasurableSet A := measurableSet_closedBall.compl
  have ho (F : Set Space) (hf : MeasurableSet F) : ν (F ∩ A) = 0 := by
    have ht : (F ∩ A) ∩ closedBall z r = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => h.1.2 h.2
    rw [← he,VectorMeasure.restrict_apply _ measurableSet_closedBall (hf.inter ha),ht,
      VectorMeasure.empty]
  obtain ⟨i,hi,_,_,h₁,h₂⟩ := ν.toJordanDecomposition_spec
  constructor
  · rw [ae_iff]
    change Raw.positive ν A = 0
    rw [Raw.positive,h₁,SignedMeasure.toMeasureOfZeroLE_apply _ _ _ ha]
    simp [ho i hi]
  rw [ae_iff]
  change Raw.negative ν A = 0
  rw [Raw.negative,h₂,SignedMeasure.toMeasureOfLEZero_apply _ _ _ ha]
  simp [ho iᶜ hi.compl]

def localize (ν : SM) (z : Space) (r : ℝ) (hr : 0 ≤ r) (hz : ν Set.univ = 0)
    (he : ν.restrict (closedBall z r) = ν) : LocalMark where
  plus := Raw.positive ν
  minus := Raw.negative ν
  fp := inferInstance
  fm := inferInstance
  zero := sub_eq_zero.mp ((Raw.diff _ MeasurableSet.univ).trans hz)
  q := z
  r := r
  nn := hr
  left := (signs ν z r he).1
  right := (signs ν z r he).2

def roomMark (V : ↥(modelRooms Y)) : LocalMark :=
  localize (geometric V.val) (avg V.val) 2 (by norm_num) (geometric_zero _)
    (geometric_local (room_data V.property).2.1.some)

def cellMark (i : Fin (keys Y).card) : LocalMark :=
  localize (residual hy (modelRooms Y) i) ((mesh Y hy).mark i) (32/4) (by norm_num)
    (residual_zero hy (Finset.Subset.refl _) i) (residual_local hy _ i)

def edgeTerm (hc : (mesh Y hy).Certificate) (E : ↥(critical Y)) : LocalMark :=
  localize ((mesh Y hy).nuEdge E.val) (Mesh.edgeMark E.val) (32/4) (by norm_num)
    ((mesh Y hy).edge_zero E.val) ((Power.regular hy).edge_local (by norm_num) hc E.val)

def testSet (M : LocalMark) (F : Set Space) := M.plus.real F - M.minus.real F

theorem mark_balance (hc : (mesh Y hy).Certificate) (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    Oler.Local.count Y F - rho*volume.real F + (adjusted hy hl (modelRooms Y)).real F =
      (∑ V : ↥(modelRooms Y), testSet (roomMark V) F) +
        (∑ i, testSet (cellMark hy i) F) +
        ∑ E : ↥(critical Y), testSet (edgeTerm hy hc E) F := by
  rw [balance hy hl (Finset.Subset.refl _) hf hb]
  congr 1
  · congr 1
    · rw [← sum_coe_sort]
      exact sum_congr rfl fun V _ => (geometric_eval V.val hf).symm.trans
        (Raw.diff (geometric V.val) hf).symm
    exact sum_congr rfl fun i _ => (Raw.diff (residual hy (modelRooms Y) i) hf).symm
  rw [← sum_coe_sort]
  exact sum_congr rfl fun E _ => (Raw.diff ((mesh Y hy).nuEdge E.val) hf).symm

end Split
end Liu.Fold.Chamber

/-! ## WallResult — Finite local balance -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


namespace Split
open scoped ENNReal
variable {F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y)
open Oler.Rays
variable (hl : (mesh Y hy).Laws)

/--
One nonnegative measure and one family of marks work for all measurable cuts. They combine model
chamber terms, cell remainders and critical edge terms.
-/
def FiniteBalance (Y : Finset Space) : Prop :=
  ∃ (Δ : Measure Space) (C : Fin (keys Y).card → LocalMark) (D : ↥(critical Y) → LocalMark),
    (∀ V ∈ modelRooms Y, 0 ≤ actualMass V) ∧
    (∀ i, (C i).r ≤ 8) ∧ (∀ E, (D E).r ≤ 8) ∧
    ∀ F : Set Space, MeasurableSet F → volume F ≠ ⊤ →
      Δ F ≠ ⊤ ∧ (∑ p ∈ Y, b*kappa Y p * atom p F) ≤ Δ.real F ∧
      Oler.Local.count Y F - rho*volume.real F + Δ.real F =
      (∑ V : ↥(modelRooms Y), testSet (roomMark V) F) +
        (∑ i, testSet (C i) F) + ∑ E, testSet (D E) F

theorem finite_balance (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hy : UnitSet Y) : FiniteBalance Y := by
  have law := Link.mesh_laws hw hs hy
  have cert := Link.certified hw hs hy
  refine ⟨adjusted hy law (modelRooms Y),cellMark hy,edgeTerm hy cert,
    fun _ hv => modelRooms_nn hw hs hy hv,fun _ => ?_,fun _ => ?_,?_⟩
  · change (32:ℝ)/4 ≤ 8
    norm_num
  · change (32:ℝ)/4 ≤ 8
    norm_num
  intro F hf hb
  refine ⟨?_,keeps_contact hy law (Finset.Subset.refl _) hf hb,mark_balance hy law cert hf hb⟩
  change (rest hy law (modelRooms Y) + collapsed hy law (modelRooms Y)) F ≠ ⊤
  let := collapsed_finite hy law (modelRooms Y)
  rw [add_apply]
  exact ENNReal.add_ne_top.mpr ⟨rest_finite hy law _ hb,measure_ne_top _ _⟩

end Split
end Liu.Fold.Chamber
