module

public import Packing.RimObstruction

/-! ## AlignWeights — Physical fine hats on both sides of the fold -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


def send (f : Space ≃ᵢ Space) (p : Space) := f (Liu.Fold.fold p)
def weightAt (f : Space ≃ᵢ Space) (j : Grid) (p : Space) := hat 1 (send f p) j

theorem send_short (f : Space ≃ᵢ Space) (x y : Space) :
    dist (send f x) (send f y) ≤ dist x y := by
  rw [send,send,f.dist_eq]
  simpa using fold_lipschitz.dist_le_mul x y

theorem hit (h : weightAt f j p ≠ 0) : dist (send f p) (point j) ≤ 2 :=
  mem_closedBall.mp ((fine_in j).2.2 _ h)

def right (f : Space ≃ᵢ Space) (j : Grid) (p : Space) :=
  if 0 ≤ level p then weightAt f j p else 0
def left (f : Space ≃ᵢ Space) (j : Grid) (p : Space) :=
  if 0 ≤ level p then 0 else weightAt f j p

theorem right_in (f : Space ≃ᵢ Space) (j : Grid) : InBall (f.symm (point j)) (right f j) := by
  unfold InBall right weightAt
  refine ⟨fun p => ?_,fun p => ?_,?_⟩
  · split <;> [exact hat_nn ..;exact le_rfl]
  · split <;> [exact hat_le ..;exact zero_le_one]
  intro p hp
  split at hp
  · rename_i hh
    have h := hit (f := f) (j := j) (p := p) hp
    rw [send,fold_right hh] at h
    rw [mem_closedBall,← f.dist_eq p,f.apply_symm_apply]
    exact h
  contradiction

theorem left_in (f : Space ≃ᵢ Space) (j : Grid) : InBall (Oler.turn (f.symm (point j))) (left f j) := by
  unfold InBall left weightAt
  refine ⟨fun p => ?_,fun p => ?_,?_⟩
  · split <;> [exact le_rfl;exact hat_nn ..]
  · split <;> [exact zero_le_one;exact hat_le ..]
  intro p hp
  split at hp
  · contradiction
  rename_i hh
  have h := hit (f := f) (j := j) (p := p) hp
  rw [send,fold_left (le_of_not_ge hh)] at h
  have he : dist p (Oler.turn (f.symm (point j))) =
      dist (Oler.turn p) (Oler.turn (Oler.turn (f.symm (point j)))) :=
    (turnLinear.dist_map ..).symm
  rw [mem_closedBall,he,turn_turn,← f.dist_eq (Oler.turn p),f.apply_symm_apply]
  exact h

variable (hy : UnitSet Y) (hc : (Oler.Power.mesh Y hy).Certificate)

def raw (f : Space ≃ᵢ Space) (j : Grid) : SM := (1/2:ℝ) • weighted hy (weightAt f j)

theorem raw_eval (f : Space ≃ᵢ Space) (j : Grid) (F : Set Space) :
    raw hy f j F = 1/2 * ∑ p ∈ Chamber.Split.sites Y, weightAt f j p * selected hy {p} F := by
  simp only [raw,smul_apply,smul_eq_mul,weighted_eval]

theorem raw_zero (f : Space ≃ᵢ Space) (j : Grid) : raw hy f j Set.univ = 0 := by
  simp [raw,smul_apply,weighted_zero]

include hc in
theorem raw_bound (f : Space ≃ᵢ Space) (j : Grid) (hf : MeasurableSet F) :
    |raw hy f j F| ≤ Chamber.Split.uniform := by
  have hh : raw hy f j F = 1/2 * (weighted hy (right f j) F + weighted hy (left f j) F) := by
    rw [raw_eval,weighted_eval,weighted_eval,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro p _
    unfold right left
    split <;> ring
  rw [hh,abs_le]
  have h₁ := abs_le.mp (weighted_bound hy hc (right_in f j) hf)
  have h₂ := abs_le.mp (weighted_bound hy hc (left_in f j) hf)
  constructor <;> linarith

end Liu.Fold.Align
end
end

/-! ## AlignIndex — Two half-weight measures with the same physical mark locations in the original grid representation -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


abbrev Tag := Grid × Bool
def code (a : Tag) : Grid := fun u => 2*a.1 u + if a.2 then 1 else 0

theorem code_inj : Function.Injective code := by
  rintro ⟨j,b⟩ ⟨k,c⟩ he
  have hi (u) := congrFun he u
  have ht := hi 0
  cases b <;> cases c <;> simp [code] at hi ht ⊢ <;> first | omega | (funext u; specialize hi u; omega)

def label (k : Grid) : Grid := (Function.invFun code k).1

@[simp] theorem label_code (t : Tag) : label (code t) = t.1 := by
  rw [label,Function.leftInverse_invFun code_inj]

def encode (J : Finset Grid) := (J ×ˢ (univ : Finset Bool)).image code

theorem sum_encode (J : Finset Grid) (g : Grid → ℝ) :
    ∑ k ∈ encode J, g (label k) = ∑ j ∈ J, 2*g j := by
  rw [encode,sum_image code_inj.injOn,sum_product]
  simp [two_mul]

theorem encoded_count (J : Finset Grid) (p : Space) :
    ((encode J).filter fun k => dist (point (label k)) p ≤ 2).card ≤ 2 * Flat.multiplicity 2 := by
  have hh : ((encode J).filter fun k => dist (point (label k)) p ≤ 2) ⊆
      encode (J.filter fun j => dist (point j) p ≤ 2) := by
    intro k hk
    obtain ⟨he,hd⟩ := mem_filter.mp hk
    obtain ⟨⟨j,b⟩,hh,rfl⟩ := mem_image.mp he
    rw [label_code] at hd
    exact mem_image_of_mem _ (mem_product.mpr
      ⟨mem_filter.mpr ⟨(mem_product.mp hh).1,hd⟩,mem_univ _⟩)
  refine (card_le_card hh).trans ?_
  rw [encode,card_image_of_injective _ code_inj,card_product,card_univ,Fintype.card_bool,mul_comm]
  exact Nat.mul_le_mul_left _ (Flat.count J p 2)

theorem cell_point (j : Grid) : cell (point j) = j := by
  funext i
  change ⌊(j i:ℝ)⌋ = j i
  simp

def grid (Y : Finset Space) (f : Space ≃ᵢ Space) :=
  (Chamber.Split.sites Y).biUnion (fun p => cube 1 (send f p))

theorem weights_sum (f : Space ≃ᵢ Space) (hp : p ∈ Chamber.Split.sites Y) :
    ∑ j ∈ grid Y f, weightAt f j p = 1 :=
  hats (fun _ h => mem_biUnion.mpr ⟨p,hp,h⟩ : cube 1 (send f p) ⊆ grid Y f)

end Liu.Fold.Align
end
end

/-! ## AlignRaw — Preservation of balance on every measurable set by regrouping with physical hats -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

variable (hy : UnitSet Y) (hc : (Oler.Power.mesh Y hy).Certificate)

def pos (hy : UnitSet Y) (f : Space ≃ᵢ Space) :=
  ∑ k ∈ encode (grid Y f), Raw.positive (raw hy f (label k))
def neg (hy : UnitSet Y) (f : Space ≃ᵢ Space) :=
  ∑ k ∈ encode (grid Y f), Raw.negative (raw hy f (label k))
instance (f : Space ≃ᵢ Space) : IsFiniteMeasure (pos hy f) := Reflected.finite_sum _ _
instance (f : Space ≃ᵢ Space) : IsFiniteMeasure (neg hy f) := Reflected.finite_sum _ _

variable (hl : (Oler.Power.mesh Y hy).Laws)
theorem net (f : Space ≃ᵢ Space) (hf : MeasurableSet F) :
    (pos hy f).real F - (neg hy f).real F = ∑ p ∈ Chamber.Split.sites Y, selected hy {p} F := by
  rw [pos,neg,Reflected.eval_sum,Reflected.eval_sum,← sum_sub_distrib]
  simp only [Raw.diff _ hf]
  rw [sum_encode _ (fun i => raw hy f i F)]
  simp only [raw_eval,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_mul,weights_sum f hp,one_mul]

include hl in
theorem raw_balance (f : Space ≃ᵢ Space) :
    pos hy f + ENNReal.ofReal rho • (volume : Measure Space) =
      (neg hy f + credit Y) + budget Y hy hl := by
  apply (Measure.ext_iff_of_iUnion_eq_univ (iUnion_closedBall_nat (0:Space))).mpr
  intro n
  apply Measure.ext
  intro A ha
  rw [Measure.restrict_apply ha,Measure.restrict_apply ha]
  let F := A ∩ closedBall (0:Space) n
  have hf : MeasurableSet F := ha.inter measurableSet_closedBall
  have hb : volume F ≠ ⊤ := measure_ne_top_of_subset Set.inter_subset_right measure_closedBall_lt_top.ne
  have hv : (ENNReal.ofReal rho • (volume : Measure Space)) F ≠ ⊤ := by
    rw [_root_.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb
  have hd := budget_finite hy hl hb
  suffices he : (pos hy f + ENNReal.ofReal rho • (volume : Measure Space)).real F =
      ((neg hy f + credit Y) + budget Y hy hl).real F by
    refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).mp he
    · rw [add_apply]; exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hv⟩
    rw [add_apply]; exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hd⟩
  rw [measureReal_add_apply (measure_ne_top _ _) hv,
    measureReal_add_apply (measure_ne_top _ _) hd,measureReal_add_apply,
    credit_real Y hf,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (show 0 ≤ rho by linarith [rho_bounds.1])]
  have hh := (net hy f hf).trans (selected_all hy hl hf hb)
  unfold budget
  linarith only [hh]

end Liu.Fold.Align
end
end

/-! ## AlignSupport — Radius-ten support and total variation after folding -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 190000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

variable (hy : UnitSet Y) (hc : (Oler.Power.mesh Y hy).Certificate)

theorem picked {ν : SM} (ho : closedBall p 8 ⊆ U) (hr : r ≤ 8)
    (he : ν.restrict (closedBall x r) = ν) (hf : MeasurableSet F) (hu : MeasurableSet U) :
    pick {p} x ν (F ∩ U) = pick {p} x ν F := by
  unfold pick
  split
  · rename_i hx
    obtain rfl : x = p := hx
    have hs := (closedBall_subset_closedBall hr).trans ho
    rw [← he,VectorMeasure.restrict_apply _ measurableSet_closedBall (hf.inter hu),
      VectorMeasure.restrict_apply _ measurableSet_closedBall hf,Set.inter_assoc,
      Set.inter_eq_self_of_subset_right hs]
  simp

include hc in
theorem at_point (ho : closedBall p 8 ⊆ U) (hf : MeasurableSet F) (hu : MeasurableSet U) :
    selected hy {p} (F ∩ U) = selected hy {p} F := by
  simp only [selected,add_apply,sums]
  congr 1
  · congr 1
    · exact sum_congr rfl fun V hv => picked ho (by norm_num : (2:ℝ) ≤ 8)
        (geometric_local (room_data hv).2.1.some) hf hu
    exact sum_congr rfl fun i _ => picked ho (by norm_num : (32:ℝ)/4 ≤ 8)
      (residual_local hy _ i) hf hu
  exact sum_congr rfl fun E _ => picked ho (by norm_num : (32:ℝ)/4 ≤ 8)
    ((Oler.Power.regular hy).edge_local (by norm_num) hc E) hf hu

theorem send_meas (f : Space ≃ᵢ Space) : Measurable (send f) :=
  f.continuous.measurable.comp fold_lipschitz.continuous.measurable

include hc in
theorem raw_local (f : Space ≃ᵢ Space) (j : Grid) (hf : MeasurableSet F) :
    raw hy f j (F ∩ send f ⁻¹' closedBall (point j) 10) = raw hy f j F := by
  rw [raw_eval,raw_eval]
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases h : weightAt f j p = 0
  · simp [h]
  have ht : closedBall p 8 ⊆ send f ⁻¹' closedBall (point j) 10 := by
    intro x hx
    change dist (send f x) (point j) ≤ 10
    exact (dist_triangle (send f x) (send f p) (point j)).trans
      ((add_le_add ((send_short f x p).trans (mem_closedBall.mp hx)) (hit h)).trans (by norm_num))
  rw [at_point hy hc ht hf (measurableSet_closedBall.preimage (send_meas _))]

include hc in
theorem raw_signs (f : Space ≃ᵢ Space) (j : Grid) :
    (∀ᵐ x ∂(Raw.positive (raw hy f j)).map (send f), dist x (point j) ≤ 10) ∧
    (∀ᵐ x ∂(Raw.negative (raw hy f j)).map (send f), dist x (point j) ≤ 10) := by
  let A := (closedBall (point j) (10:ℝ))ᶜ
  have ha : MeasurableSet A := measurableSet_closedBall.compl
  have ho (F : Set Space) (hf : MeasurableSet F) : raw hy f j (F ∩ send f ⁻¹' A) = 0 := by
    rw [← raw_local hy hc f j (hf.inter (ha.preimage (send_meas f))),
      Set.inter_assoc,← Set.preimage_inter,show A ∩ closedBall (point j) 10 = ∅ from
        Set.compl_inter_self _,Set.preimage_empty,Set.inter_empty,
      VectorMeasure.empty]
  obtain ⟨i,hi,_,_,h₁,h₂⟩ := (raw hy f j).toJordanDecomposition_spec
  constructor
  · rw [ae_iff]
    change ((Raw.positive (raw hy f j)).map (send f)) A = 0
    rw [Measure.map_apply (send_meas _) ha,Raw.positive,h₁,SignedMeasure.toMeasureOfZeroLE_apply _ _ _
      (ha.preimage (send_meas _))]
    simp [ho i hi]
  rw [ae_iff]
  change ((Raw.negative (raw hy f j)).map (send f)) A = 0
  rw [Measure.map_apply (send_meas _) ha,Raw.negative,h₂,SignedMeasure.toMeasureOfLEZero_apply _ _ _
    (ha.preimage (send_meas _))]
  simp [ho iᶜ hi.compl]

end Liu.Fold.Align
end
end

/-! ## AlignMark — Bounded local marks and test identities on the physical grid -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

variable (hy : UnitSet Y) (hc : (Oler.Power.mesh Y hy).Certificate)

theorem mass_map (f : Space ≃ᵢ Space) (μ : Measure Space) :
    (μ.map (send f)).real Set.univ = μ.real Set.univ := by
  rw [measureReal_def,Measure.map_apply (send_meas _) MeasurableSet.univ,Set.preimage_univ,
    measureReal_def]

def mark (f : Space ≃ᵢ Space) (j : Grid) : LocalMark where
  plus := (Raw.positive (raw hy f j)).map (send f)
  minus := (Raw.negative (raw hy f j)).map (send f)
  fp := inferInstance
  fm := inferInstance
  zero := by
    rw [mass_map,mass_map]
    exact sub_eq_zero.mp ((Raw.diff _ MeasurableSet.univ).trans (raw_zero hy f j))
  q := point j
  r := 10
  nn := by norm_num
  left := (raw_signs hy hc f j).1
  right := (raw_signs hy hc f j).2

theorem scale (f : Space ≃ᵢ Space) (j : Grid) : (mark hy hc f j).scale ≤ scaleBound := by
  simp only [LocalMark.scale,mark,mass_map,scaleBound]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  obtain ⟨i,hi,_,_,hp,hn⟩ := (raw hy f j).toJordanDecomposition_spec
  rw [Raw.positive,Raw.negative,hp,hn,
    SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ MeasurableSet.univ,
    SignedMeasure.toMeasureOfLEZero_real_apply _ _ _ MeasurableSet.univ,Set.inter_univ,Set.inter_univ]
  linarith only [(abs_le.mp (raw_bound hy hc f j hi)).2,
    (abs_le.mp (raw_bound hy hc f j hi.compl)).1]

theorem eval_mark (f : Space ≃ᵢ Space) (j : Grid) (hf : MeasurableSet F) :
    testSet (mark hy hc f j) F = raw hy f j (send f ⁻¹' F) := by
  simp only [testSet,mark,measureReal_def,Measure.map_apply (send_meas _) hf]
  exact Raw.diff _ (hf.preimage (send_meas _))

theorem map_sum {α : Type} (f : Space ≃ᵢ Space) (P : Finset α) (g : α → Measure Space) :
    (∑ i ∈ P, g i).map (send f) = ∑ i ∈ P, (g i).map (send f) := by
  apply Measure.ext
  intro A ha
  simp only [Measure.map_apply (send_meas f) ha,_root_.sum_apply]

end Liu.Fold.Align
end
end

/-! ## AlignTransport — Transporting balance and applying the upstream contact and shallow compensation bounds -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


variable (a₀ : HalfPacking) (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)

theorem budget_window (hy : UnitSet a₀.Y) (hl : (Oler.Power.mesh a₀.Y hy).Laws)
    (hc : (Oler.Power.mesh a₀.Y hy).Certificate) (hw : WeightedKissing) :
    ∃ w : Window a₀.X (shallowSet a₀) upperHalf level,
      w.Δ = (budget a₀.Y hy hl).map Liu.Fold.fold := by
  obtain ⟨g,hg,hd,hr⟩ := folded_reserve a₀ hw hy hl
  refine ⟨⟨fineSet a₀.Y,folded hy hc,folded_scale hy hc,fun _ => rfl,fold_count (fineSet a₀.Y),
    (budget a₀.Y hy hl).map Liu.Fold.fold,standard_contact a₀ hy hl,g,hg,hd,hr,?_⟩,rfl⟩
  rw [folded_measure hy hl hc (Finset.Subset.refl _),← credit_count a₀]
  ac_rfl

theorem through (f : Space ≃ᵢ Space) (μ : Measure Space) :
    (μ.map Liu.Fold.fold).map f = μ.map (send f) :=
  Measure.map_map f.continuous.measurable fold_lipschitz.continuous.measurable

theorem transport (hy : UnitSet a₀.Y) (hl : (Oler.Power.mesh a₀.Y hy).Laws)
    (hc : (Oler.Power.mesh a₀.Y hy).Certificate)
    (hf : MeasurePreserving f volume volume) (hD : MeasurableSet D) (he : f ⁻¹' D = upperHalf) :
    let J := encode (grid a₀.Y f)
    let M := fun k => mark hy hc f (label k)
    (posSum J M + ENNReal.ofReal rho • (volume.restrict D + volume.restrict D)) +
      credit ((shallowSet a₀).image f) =
      (negSum J M + (credit (a₀.X.image f) + credit (a₀.X.image f))) +
        ((budget a₀.Y hy hl).map Liu.Fold.fold).map f := by
  have h := congrArg (Measure.map Liu.Fold.fold) (raw_balance hy hl f)
  have hm := fold_lipschitz.continuous.measurable
  rw [Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable,fold_volume,
    Measure.map_add _ _ hm,Measure.map_add _ _ hm] at h
  have h₁ := congrArg (Measure.map f) h
  have h₂ := congrArg (Measure.map f) (credit_count a₀)
  have hv := (hf.restrict_preimage hD).map_eq
  rw [he] at hv
  simp only [Measure.map_add _ _ hf.measurable,Measure.map_smul _ hf.measurable.aemeasurable,
    hv,iso_credit,through] at h₁ h₂
  dsimp only
  rw [← h₂,through]
  rw [pos,neg,map_sum,map_sum] at h₁
  let M := fun k => mark hy hc f (label k)
  change (posSum (encode (grid a₀.Y f)) M + _) = (negSum (encode (grid a₀.Y f)) M + _) + _ at h₁
  rw [h₁]
  ac_rfl

def Physical (w : Window Y S D d) : Prop :=
  ∃ (a₀ : HalfPacking) (f : Space ≃ᵢ Space) (hc : (Oler.Power.mesh a₀.Y a₀.packingY).Certificate),
    a₀.X.image f = Y ∧ (∀ p, d (f p) = level p) ∧
    w.J = encode (grid a₀.Y f) ∧ w.M = fun k => mark a₀.packingY hc f (label k)

include hw hs in
theorem physical_window (hf : MeasurePreserving f volume volume) (hD : MeasurableSet D)
    (he : f ⁻¹' D = upperHalf) (hd : ∀ p, d (f p) = level p) :
    ∃ w : Window (a₀.X.image f) ((shallowSet a₀).image f) D d, Physical w := by
  let hy := a₀.packingY
  let hc := Link.certified hw hs hy
  let hl := Link.mesh_laws hw hs hy
  obtain ⟨w,hw'⟩ := budget_window a₀ hy hl hc hw
  let v := w.move f hf hD he hd
  have hΔ : v.Δ = ((budget a₀.Y hy hl).map Liu.Fold.fold).map f := congrArg (Measure.map f) hw'
  refine ⟨⟨encode (grid a₀.Y f),fun k => mark hy hc f (label k),fun _ => scale hy hc f _,
    fun _ => rfl,encoded_count (grid a₀.Y f),v.Δ,v.contact,v.ξ,v.finite,v.dominates,v.reserve,?_⟩,
    a₀,f,hc,rfl,hd,rfl,rfl⟩
  rw [hΔ]
  exact transport a₀ hy hl hc hf hD he

end Liu.Fold.Align
end
end

/-! ## AlignAtlas — Compatible windows on one physical fine grid for all support planes -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


open Rim Oler.Rays

theorem make (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hy : UnitSet Y) (hn : ‖z‖ = 1) (h : ∀ p ∈ Y, 0 ≤ height x z p) :
    ∃ w : Window Y (shallow Y x z) (half x z) (height x z), Physical w := by
  obtain ⟨f,hf,hd⟩ := frame_exists x hn
  let X := Y.image f.symm
  have hh : ∀ p ∈ X, 0 ≤ level p := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rw [← hd,f.apply_symm_apply]
    exact h q hq
  obtain ⟨a,hx,hS⟩ := pack_upper (Circular.unit_image hy f.symm) hh
  have hm : MeasurableSet (half x z) :=
    (isClosed_le continuous_const (show Continuous (height x z) by unfold height; fun_prop)).measurableSet
  have he : f ⁻¹' half x z = upperHalf := by
    ext p
    change 0 ≤ height x z (f p) ↔ 0 ≤ level p
    rw [hd]
  have hs₁ : X.image f = Y := by
    unfold X
    rw [image_image]
    simp [Function.comp_def]
  have hs₂ : (shallowSet a).image f = shallow Y x z := by
    rw [hS,shallow]
    change (X.filter _).image f = Y.filter _
    conv_rhs => rw [← hs₁]
    ext p
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨q,⟨hq,hl⟩,rfl⟩
      exact ⟨⟨q,hq,rfl⟩,by rwa [hd]⟩
    rintro ⟨⟨q,hq,rfl⟩,hl⟩
    rw [hd] at hl
    exact ⟨q,⟨hq,hl⟩,rfl⟩
  have hm' := physical_window a hw hs hf hm he hd
  rw [hx,hs₁,hs₂] at hm'
  exact hm'

theorem cover_all (hc : IsCompact D) (hL : 0 < L) :
    ∃ G : Finset Grid, (∀ p ∈ D, cube L p ⊆ G) ∧ ∀ i, i ∈ G ↔ hits D L i := by
  obtain ⟨b,hb⟩ := hc.isBounded.subset_closedBall 0
  have hf : {i | hits D L i}.Finite := by
    by_contra hn
    obtain ⟨J,hJ,he⟩ := Set.Infinite.exists_subset_card_eq hn (Flat.multiplicity ((2*L+b)/L)+1)
    have h : (J.filter fun j => dist (point j) 0 ≤ (2*L+b)/L) = J := by
      apply filter_true_of_mem
      intro j hj
      obtain ⟨p,hp,hd⟩ := hJ hj
      have hp' := (dist_triangle _ p 0).trans (add_le_add hd (mem_closedBall.mp (hb hp)))
      rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hL.le] at hp'
      rw [dist_zero_right,le_div_iff₀ hL,mul_comm]
      exact hp'
    have hu := Flat.count J 0 ((2*L+b)/L)
    rw [h,he] at hu
    omega
  obtain ⟨G,hG⟩ := hf.exists_finset_coe
  have he (i : Grid) : i ∈ G ↔ hits D L i := Set.ext_iff.mp hG i
  exact ⟨G,fun p hp i hi => (he i).mpr ⟨p,hp,cube_range hL hi⟩,he⟩


theorem same_choice {d₁ d₂ : Space → ℝ} (h₁ : ∃ w : WindowAt Y d₁, Physical w)
    (h₂ : ∃ w : WindowAt Y d₂, Physical w) (he : d₁ = d₂) :
    h₁.choose.gather = h₂.choose.gather := by subst d₂; rfl

structure Regular (v : Atlas D Y L) : Prop extends Coherent v where
  full : ∀ i, i ∈ v.G ↔ hits D L i
  phys : ∀ i, Physical (v.windows i)

theorem construct (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hy : UnitSet Y) (hc : IsCompact D) (hd : (Y : Set Space) ⊆ D)
    (hn : ∀ x ∈ frontier D, ∃ z, Inward D x z) (hl : 6912 ≤ L) :
    ∃ v : Atlas D Y L, Regular v := by
  have hp : 0 < L := by linarith
  obtain ⟨G,hG,ht⟩ := cover_all hc hp
  obtain ⟨x,hx⟩ := distant hc
  have hu : ∀ p ∈ D, 0 ≤ height x pole p := fun p h => le_trans (by norm_num) (hx p h)
  have choice (i : Grid) : ∃ w : ChartAt Y D L i, Physical w.data ∧
      (Touch D L i → w.x ∈ frontier D ∧ Inward D w.x w.n ∧ dist (L • point i) w.x ≤ 2*L) ∧
      (¬ Touch D L i → height w.x w.n = height x pole) := by
    by_cases he : Touch D L i
    · obtain ⟨p,hp,hd'⟩ := he
      obtain ⟨m,hm⟩ := hn p hp
      obtain ⟨w,hphys⟩ := make hw hs hy hm.unit (fun _ h => hm.lower _ (hd h))
      exact ⟨⟨p,m,hm.unit,hm.lower,w,half p m,
        Or.inr ⟨p,m,hp,hm,by linarith,rfl⟩,fun _ => rfl,fun _ => ⟨hp,hm,hd'⟩⟩,
        hphys,fun _ => ⟨hp,hm,hd'⟩,fun h => (h ⟨p,hp,hd'⟩).elim⟩
    obtain ⟨w,hphys⟩ := make hw hs hy pole_norm (fun _ h => hu _ (hd h))
    refine ⟨⟨x,pole,pole_norm,hu,w,D,Or.inl rfl,?_,?_⟩,hphys,fun h => (he h).elim,fun _ => rfl⟩
    · intro hi
      have hh := (window_cases hc.isClosed hi).resolve_right he
      exact (full_hat hp (hh.trans (show D ⊆ half x pole from fun p h => hu p h))).trans
        (full_hat hp hh).symm
    rintro ⟨p,h⟩
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact False.elim ((hx p (hd h)).not_gt h')
  choose w hw₀ hw₁ hw₂ using choice
  let f := fun i => height (w i).x (w i).n
  have hW (i) : ∃ v : WindowAt Y (f i), Physical v := ⟨(w i).data,hw₀ i⟩
  let g : ∀ i, ChartAt Y D L i := fun i => { w i with data := (hW i).choose }
  exact ⟨⟨hl,hd,G,hG,fun i => (ht i).mp,g⟩,
    ⟨fun i k h => same_choice (hW i) (hW k) h,
      fun i k hi hk => (hw₂ i hi).trans (hw₂ k hk).symm,hw₁⟩,
      ht,fun i => (hW i).choose_spec⟩

end Liu.Fold.Align
end
end

/-! ## AlignGather — Identifying the continuous fine hat weight at every regrouped site -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


variable {w : Window Y S D d}

theorem bucket (w : Window Y S D d) (j : Grid) (F : Set Space) :
    testSet (w.gather j) F =
      ∑ k ∈ w.J, if w.label k = j then testSet (w.M k) F else 0 := by
  rw [← sum_filter]
  simp only [testSet,Window.gather,posSum,negSum,Reflected.eval_sum,Window.bucket,sum_sub_distrib]

theorem gathered (hw : Physical w) :
    ∃ (a₀ : HalfPacking) (f : Space ≃ᵢ Space),
      a₀.X.image f = Y ∧ (∀ p, d (f p) = level p) ∧
      ∀ j F, MeasurableSet F → testSet (w.gather j) F =
        weighted a₀.packingY (weightAt f j) (send f ⁻¹' F) := by
  obtain ⟨a₀,f,hc,hx,hd,hJ,hM⟩ := hw
  refine ⟨a₀,f,hx,hd,?_⟩
  intro j F hf
  rw [bucket w,hJ]
  have he (k) : w.label k = label k := by
    rw [Window.label,hM]
    exact cell_point _
  simp only [he,hM,eval_mark _ _ _ _ hf]
  rw [sum_encode _ (fun m => if m = j then raw a₀.packingY f m (send f ⁻¹' F) else 0)]
  by_cases hj : j ∈ grid a₀.Y f
  · rw [sum_eq_single_of_mem j hj (fun k _ hk => by rw [ite_eq_right hk,mul_zero]),
      ite_eq_left rfl,raw_eval,weighted_eval]
    ring
  rw [sum_eq_zero (fun k hk => by
    rw [ite_eq_right (show k ≠ j from fun he => hj (he ▸ hk)),mul_zero]),weighted_eval]
  symm
  apply sum_eq_zero
  intro p hp
  by_cases h : weightAt f j p = 0
  · rw [h,zero_mul]
  have hu := support (lt_of_le_of_ne (hat_nn 1 (send f p) j) (Ne.symm h))
  exact (hj (mem_biUnion.mpr ⟨p,hp,hu⟩)).elim

theorem sent (hd : ∀ p, d (f p) = level p) (p : Space) : 0 ≤ d (send f p) := by
  rw [send,hd,Liu.Fold.fold,level_loc]
  exact abs_nonneg _

theorem one_side (hw : Physical w) (hd : Continuous d) (j : Grid) :
    (∀ᵐ x ∂(w.gather j).plus, 0 ≤ d x) ∧ (∀ᵐ x ∂(w.gather j).minus, 0 ≤ d x) := by
  obtain ⟨a₀,f,hc,hx,h,hJ,hM⟩ := hw
  have hu (μ : Measure Space) : ∀ᵐ x ∂μ.map (send f), 0 ≤ d x :=
    (ae_map_iff (send_meas _).aemeasurable
      (show MeasurableSet {p | 0 ≤ d p} from isClosed_le continuous_const hd |>.measurableSet)).mpr
        (Eventually.of_forall (sent h))
  simp only [Window.gather,posSum,negSum,hM,mark]
  exact ⟨ae_finsetSum_measure_iff.mpr fun _ _ => hu _,ae_finsetSum_measure_iff.mpr fun _ _ => hu _⟩

end Liu.Fold.Align
end
end

/-! ## AlignSeen — Cancellation of the common test sum by visibility of the reference measure in all active windows -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

theorem cube_tight (hl : 0 < L) (hi : i ∈ cube L p) :
    dist (L • point i) p ≤ 1.75*L := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  have hh (k : Fin 3) :
      dist ((L • point (Liu.Fold.corner L p u)) k) (p k) ^ 2 ≤ L^2 := by
    apply pow_le_pow_left₀ dist_nonneg _ 2
    change dist (L * ((⌊p k / L⌋ + if u k then 1 else 0 : ℤ) : ℝ)) (p k) ≤ L
    have h₁ := (le_div_iff₀ hl).mp (Int.floor_le (p k / L))
    have h₂ := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (p k / L))
    rw [Real.dist_eq,abs_le]
    split <;> push_cast <;> constructor <;> linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith [hh 0,hh 1,hh 2,sq_nonneg L]

open Rim
variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
  (hv : Regular v) (hj : j ∈ u.J) (he : u.ctl.e j ≤ 1)

include hv hj he in
theorem push_in (hi : i ∈ v.G) (hr : reach L j i)
    (hp : dist p (point j) ≤ 12) (hd : 0 ≤ v.depth i p) :
    ∃ b ∈ dilate K t, dist p b ≤ 3 := by
  by_cases ho : Touch (dilate K t) L i
  swap
  · exact ⟨p,core v u.closed hr hi ho (by linarith [v.large] : (12:ℝ) ≤ L/10)
      (mem_closedBall.mpr hp),by simp⟩
  obtain ⟨hx,hm⟩ := touch_range v hv.toCoherent hr ho
  have hn := u.ctl.nn j hj
  have hq : dist (point j) p ≤ 100*L := by linarith [dist_comm (point j) p,v.large]
  have ht := Flat.push (u.ctl.wall _ hj) hm u.large hn (he.trans u.large) (u.near hj hx)
    (by linarith [u.near hj hq,u.large] : ‖p-u.ctl.y j‖ ≤ 7*(100*L)) hd
  refine ⟨_,ht,?_⟩
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),hm.unit]
  linarith

def activeGrid (v : Atlas D Y L) (j : Grid) := v.G.filter (reach L j)

include hv hj he in
theorem visible (hi : i ∈ v.G) (hr : reach L j i)
    (hp : dist p (point j) ≤ 12) (hd : 0 ≤ v.depth i p) :
    cube L p ⊆ activeGrid v j := by
  obtain ⟨b,hb,hq⟩ := push_in u v hv hj he hi hr hp hd
  intro k hk
  have hh := cube_tight v.positive hk
  refine mem_filter.mpr ⟨(hv.full _).mpr ⟨b,hb,?_⟩,?_⟩
  · linarith [dist_triangle (L • point k) p b,v.large]
  unfold reach
  linarith [dist_triangle (L • point k) p (point j),v.large]

include hv hj he in
theorem seen (hi : i ∈ v.G) (hr : reach L j i) :
    ((v.windows i).gather j).Seen L (activeGrid v j) := by
  let M := (v.windows i).gather j
  have hd : Continuous (v.depth i) := by unfold Atlas.depth height; fun_prop
  obtain ⟨hp,hq⟩ := one_side (hv.phys i) hd j
  exact ⟨(M.left.and hp).mono fun p h => visible u v hv hj he hi hr h.1 h.2,
    (M.right.and hq).mono fun p h => visible u v hv hj he hi hr h.1 h.2⟩

include hv hj he in
theorem subtract (hi : i ∈ activeGrid v j) :
    flux v j = ∑ k ∈ activeGrid v j,
      (((v.windows k).gather j).test L k - ((v.windows i).gather j).test L k) := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hi
  rw [sum_sub_distrib,Mark.cancel _ _ _ (seen u v hv hj he hi hr),sub_zero]
  exact compact_flux v j

end Liu.Fold.Align
end
end
