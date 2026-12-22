module

public import Packing.WallResult

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## CutDebit — Bounding the negative chamber contribution by actual dihedral angles -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


def debit (Y V : Finset Space) (k : Key) (p : Space) :=
  b/(2*π) * ∑ q ∈ V.erase p, side Y V k p q * value p q

def bill (V : Finset Space) (p : Space) :=
  b/(2*π) * ∑ q ∈ V.erase p, dihedral (hull V) p q * value p q

theorem debit_nn (Y V : Finset Space) (k : Key) (p : Space) :
    0 ≤ debit Y V k p := by
  have hb : 0 ≤ b := by linarith [b_bounds.1]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) (kiss_nonneg _))

include hy in
theorem debit_sum (hv : V ∈ modelRooms Y) (hp : p ∈ V) :
    ∑ k ∈ chamberKeys Y V, debit Y V k p = bill V p := by
  obtain ⟨hs,⟨D⟩,hw,_⟩ := room_data hv
  have he := D.coeff_sum hy hs hw hp
  unfold sectorCoef actualCoef at he
  rw [sum_sub_distrib,← mul_sum,D.solid_sum hy hs hw hp] at he
  exact sub_right_inj.mp he

theorem angle_bound (V : Finset Space) (p q : Space) : dihedral (hull V) p q ≤ 2*π := by
  rw [dihedral,← Edge.full_ball]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply measureReal_mono _ measure_closedBall_lt_top.ne
  intro x hx
  rw [mem_closedBall,dist_zero_right];exact hx.1

theorem six (hv : V ∈ modelRooms Y) : V.card ≤ 6 := by
  obtain ⟨_,⟨D⟩,_⟩ := room_data hv
  rcases D.size with e|e <;> omega

include hy in
theorem bill_bound (hv : V ∈ modelRooms Y) (hp : p ∈ V) : bill V p ≤ 6*b := by
  have hb : 0 ≤ b := by linarith [b_bounds.1]
  have hs := (room_data hv).1
  have hh : (∑ q ∈ V.erase p, dihedral (hull V) p q * value p q) ≤
      ∑ _ ∈ V.erase p, 2*π := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hn,hq⟩ := mem_erase.mp hq
    have hu : 1 ≤ ‖p-q‖ := by
      nlinarith [hy (hs hp) (hs hq) hn.symm,norm_nonneg (p-q)]
    exact (mul_le_mul_of_nonneg_right (angle_bound ..) (kiss_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) (kiss_le_one hu))
  have ht : ((V.erase p).card : ℝ) ≤ 6 := by
    exact_mod_cast (card_le_card (erase_subset p V)).trans (six hv)
  rw [sum_const,nsmul_eq_mul] at hh
  unfold bill
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_right ht (by positivity))) (by positivity : 0 ≤ b/(2*π))).trans ?_
  apply le_of_eq;field_simp

include hy in
theorem bills (hv : V ∈ modelRooms Y) : ∑ p ∈ V, bill V p ≤ 36*b := by
  have h := sum_le_sum (fun p hp => bill_bound hy hv hp)
  rw [sum_const,nsmul_eq_mul] at h
  have hc : (V.card:ℝ) ≤ 6 := by exact_mod_cast six hv
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ b by linarith [b_bounds.1])]

end Liu.Fold.Chamber.Split

/-! ## CutBill — Two-sided piece bounds from zero total mass and complementary cuts -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


def extent (V : Finset Space) :=
  rho*volume.real (hull V) + ∑ p ∈ V, bill V p

def cap := rho*volume.real (closedBall (0:Space) 2) + 36*b

theorem cap_nn : 0 ≤ cap := add_nonneg
    (mul_nonneg (by linarith [rho_bounds.1]) measureReal_nonneg) (by linarith [b_bounds.1])

include hy in
theorem extent_bound (hv : V ∈ modelRooms Y) : extent V ≤ cap := by
  obtain ⟨_,⟨D⟩,_⟩ := room_data hv
  have hh : hull V ⊆ closedBall (avg V) 2 :=
    convexHull_min (fun _ h => mem_closedBall.mpr (by linarith [D.center h])) (convex_closedBall ..)
  have h := measureReal_mono (μ := volume) hh measure_closedBall_lt_top.ne
  rw [Mesh.ball_vol] at h
  exact add_le_add (mul_le_mul_of_nonneg_left h (by linarith [rho_bounds.1])) (bills hy hv)

def portion (Y V : Finset Space) (k : Key) :=
  rho * volume.real (body Y k ∩ hull V) + ∑ p ∈ V, debit Y V k p

theorem portion_nn (Y V : Finset Space) (k : Key) : 0 ≤ portion Y V k :=
  add_nonneg (mul_nonneg (by linarith [rho_bounds.1]) measureReal_nonneg)
    (sum_nonneg fun _ _ => debit_nn ..)

include hy in
theorem portion_bound (hv : V ∈ modelRooms Y) :
    ∑ k ∈ chamberKeys Y V, portion Y V k ≤ cap := by
  obtain ⟨hs,⟨D⟩,hw,_⟩ := room_data hv
  unfold portion
  rw [sum_add_distrib,← mul_sum,D.volume_sum hy hs hw,sum_comm,
    sum_congr rfl (fun p hp => debit_sum hy hv hp)]
  exact le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left (hull_finite V))
      (by linarith [rho_bounds.1] : 0 ≤ rho)) _) (extent_bound hy hv)

theorem atom_debit {a d : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (p : Space)
    (hf : MeasurableSet F) : -d ≤ (a-d) * atom p F := by
  rw [atom_eval _ hf]
  split <;> linarith

theorem core_lower (Y V : Finset Space) (k : Key) (hf : MeasurableSet F) :
    -(portion Y V k) ≤ core Y V k F := by
  have h : ∑ p ∈ V, -debit Y V k p ≤ ∑ p ∈ V, sectorCoef Y V k p * atom p F := by
    apply sum_le_sum
    intro p _
    have hb : 0 ≤ b := by linarith [b_bounds.1]
    exact atom_debit (debit_nn ..)
      (mul_nonneg (by positivity) (mul_nonneg (by norm_num) measureReal_nonneg)) p hf
  rw [sum_neg_distrib] at h
  have hh := measureReal_mono (μ := volume) (show F ∩ (body Y k ∩ hull V) ⊆
    body Y k ∩ hull V from Set.inter_subset_right)
    (measure_ne_top_of_subset Set.inter_subset_right (hull_finite V))
  rw [core_eval Y V k hf,portion]
  linarith only [h,mul_le_mul_of_nonneg_left hh (by linarith [rho_bounds.1] : 0 ≤ rho)]

theorem balanced_abs {ν : SM} {c : ℝ} (hz : ν Set.univ = 0)
    (hl : ∀ U, MeasurableSet U → -c ≤ ν U) (hf : MeasurableSet F) : |ν F| ≤ c := by
  have hh := hl _ hf.compl
  rw [VectorMeasure.of_compl hf,hz] at hh
  exact abs_le.mpr ⟨hl _ hf,by linarith⟩

end Liu.Fold.Chamber.Split

/-! ## CutCost — Uniform bounds on chamber terms and sums of absolute cell contributions -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


include hl in
theorem fragment_cost (hv : V ∈ modelRooms Y) (i : Fin (keys Y).card) (hf : MeasurableSet F) :
    |fragment hy V i F| ≤ if (idx Y i).1 ⊆ V then portion Y V (idx Y i) else 0 := by
  apply balanced_abs (fragment_zero hy hv i) _ hf
  intro U hu
  rw [fragment_eval hy V i hu]
  have h₁ := mul_nonneg (by linarith [tau_lower] : 0 ≤ tau)
    ((mesh Y hy).exposed.nonneg i (hu.inter (show MeasurableSet (interior (hull V)) from
      isOpen_interior.measurableSet)))
  have h₂ := mul_nonneg (fraction_nn Y V (idx Y i)) ((mesh Y hy).bonus_nonneg hl i hu)
  refine le_trans ?_ ((le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂))
  split
  · exact core_lower Y V _ hu
  simp

include hl in
theorem fragment_sum (hv : V ∈ modelRooms Y) (hf : MeasurableSet F) :
    ∑ i, |fragment hy V i F| ≤ cap := by
  refine (sum_le_sum (fun i _ => fragment_cost hy hl hv i hf)).trans ?_
  rw [sum_idx Y (fun k => if k.1 ⊆ V then portion Y V k else 0),← sum_filter]
  exact portion_bound hy hv

include hl in
theorem geometric_cost (hv : V ∈ modelRooms Y) (hf : MeasurableSet F) :
    |geometric V F| ≤ cap := by
  obtain ⟨hs,⟨D⟩,hw,_⟩ := room_data hv
  refine (balanced_abs (geometric_zero V) ?_ hf).trans (extent_bound hy hv)
  intro U hu
  have h : ∑ p ∈ V, -bill V p ≤ ∑ p ∈ V, actualCoef V p * atom p U := by
    refine sum_le_sum fun p hp => ?_
    have hb : 0 ≤ b := by linarith [b_bounds.1]
    have hd : 0 ≤ bill V p := by
      rw [← debit_sum hy hv hp];exact sum_nonneg fun _ _ => debit_nn ..
    exact atom_debit hd (mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) measureReal_nonneg)) p hu
  have he := mul_nonneg (D.actual_nonnegative hy hs hw hl) (atom_nonneg (avg V) hu)
  have hh := measureReal_mono (μ := volume) (show U ∩ hull V ⊆ hull V from Set.inter_subset_right)
    (hull_finite V)
  rw [sum_neg_distrib] at h
  rw [geometric_eval V hu,Tet.term,extent]
  linarith only [h,he,mul_le_mul_of_nonneg_left hh (by linarith [rho_bounds.1] : 0 ≤ rho)]

include hl in
theorem fragment_location (hv : V ∈ modelRooms Y) (i : Fin (keys Y).card)
    (hf : MeasurableSet F) (hn : fragment hy V i F ≠ 0) :
    dist (avg V) ((mesh Y hy).mark i) ≤ 2 := by
  have h := fragment_cost hy hl hv i hf
  have he : (idx Y i).1 ⊆ V := by
    by_contra ho
    rw [ite_eq_right ho] at h
    exact (abs_pos.mpr hn).not_ge h
  obtain ⟨_,⟨D⟩,_⟩ := room_data hv
  obtain ⟨p,hp⟩ := (idx_valid hy i).data.2.1
  rw [dist_comm]
  exact mem_closedBall.mp (D.near (he hp) ((dist_comm ..).trans_le ((idx_valid hy i).near hp)))

end Liu.Fold.Chamber.Split
