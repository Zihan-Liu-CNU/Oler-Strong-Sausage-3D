module

public import Packing.Surface

/-!
# Endpoint contributions on the power diagram

Split noncritical scores among supporting sites. Overcounting ties in nearest-site deductions
avoids a measurable tie-breaking rule.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise RealInnerProductSpace Topology
namespace Liu.Link
open Oler Oler.Local MeasureTheory Real Metric Finset
namespace Sector
open Oler.Power

variable {X : Finset Space} {r : ℝ}
abbrev Index (X : Finset Space) := Fin (keys X).card
abbrev points (X : Finset Space) (c : Index X) := (idx X c).1

def outside (X : Finset Space) (r : ℝ) (c : Index X) :=
  body X (idx X c) \ parallel X r

def debit (X : Finset Space) (r : ℝ) (c : Index X) (p : Space) :=
  outside X r c ∩ Cells.cell (points X c) p

def pool (hx : UnitSet X) (c : Index X) :=
  if ((mesh X hx).crit c).Nonempty then 0 else (mesh X hx).gamma c

def give (hx : UnitSet X) (r : ℝ) (c : Index X) (p : Space) :=
  if p ∈ points X c then
    pool hx c / (points X c).card - rho * volume.real (debit X r c p)
  else 0

theorem debit_cover (hx : UnitSet X) (r : ℝ) (c : Index X) :
    outside X r c ≤ᵐ[volume] ⋃ p ∈ points X c, debit X r c p := by
  have hk := idx_valid hx c
  filter_upwards [hk.ae_region hx] with x he
  intro hx'
  obtain ⟨_,z,a,hz,ha⟩ := he hx'.1
  have hn : (supp X a).Nonempty := ha.symm ▸ hk.data.2.1
  obtain ⟨p,hp,hp'⟩ := hz.1.vertex hn
  rw [ha] at hp
  obtain ⟨q,hq,hmin⟩ := (points X c).exists_min_image (dist x) hk.data.2.1
  have hpr : x ∈ closedBall p R :=
    closed_iff.mpr (by linarith [small X x z,sq_nonneg ‖x-z‖])
  exact Set.mem_iUnion₂.mpr ⟨q,hq,hx',mem_closedBall.mpr
    ((hmin _ hp).trans (mem_closedBall.mp hpr)),hmin⟩

theorem debit_sum (hx : UnitSet X) (r : ℝ) (c : Index X) :
    volume.real ((mesh X hx).bulk.body c) - (mesh X hx).bulk.part c (parallel X r) ≤
    ∑ p ∈ points X c, volume.real (debit X r c p) := by
  have hf : volume (body X (idx X c)) ≠ ⊤ := (mesh X hx).bulk.finite c
  have hu : volume (⋃ p ∈ points X c, debit X r c p) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (measure_mono (Set.iUnion₂_subset fun _ _ =>
      fun _ h => h.1.1))
  have h : volume.real (outside X r c) ≤ ∑ p ∈ points X c, volume.real (debit X r c p) :=
    (ENNReal.toReal_mono hu (measure_mono_ae (debit_cover hx r c))).trans
      (measureReal_biUnion_finset_le _ _)
  rw [Pieces.part,part_apply (parallel_compact X r).measurableSet,Set.inter_comm]
  change volume.real (body X (idx X c)) - volume.real (body X (idx X c) ∩ parallel X r) ≤ _
  unfold outside at h
  linarith only [h,measureReal_inter_add_sdiff (μ := volume) (parallel_compact X r).measurableSet hf]

theorem cell_payment (hx : UnitSet X) (r : ℝ) (c : Index X) :
    (∑ i, give hx r c (site X i)) ≤ available (mesh X hx) r c := by
  have hk := (idx_valid hx c).data
  have ht : (∑ p ∈ X,give hx r c p) = ∑ p ∈ points X c,
      (pool hx c/(points X c).card - rho*volume.real (debit X r c p)) := by
    unfold give
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hk.1]
  rw [site_sum X (give hx r c),ht,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hn : ((points X c).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hk.2.1).ne'
  rw [mul_div_cancel₀ _ hn]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (debit_sum hx r c) B.rho_pos.le) _

def distribution (hx : UnitSet X) (r : ℝ) : Allocation (mesh X hx) r where
  share c i := give hx r c (site X i)
  local_bound := cell_payment hx r

theorem full_ball (h : DeepBalls X) (hr : B.rStar ≤ r) {i : Fin X.card} (hi : i ∈ deep X) :
    closedBall (site X i) R ⊆ parallel X r := by
  have hs : closedBall (site X i) R ⊆ closedBall (site X i) (1/2+r) := by
    apply closedBall_subset_closedBall
    unfold R
    linarith [rho_bounds.2,B.rStar_bounds.1]
  have he := closedBall_add_closedBall (by norm_num : (0:ℝ) ≤ 1/2)
    (show 0 ≤ r by linarith [B.rStar_bounds.1]) (site X i) 0
  rw [add_zero] at he
  rw [← he] at hs
  exact hs.trans (Set.add_subset_add_right (h i hi))

theorem no_debit (h : DeepBalls X) (hr : B.rStar ≤ r) {i : Fin X.card} (hi : i ∈ deep X)
    (c : Index X) : debit X r c (site X i) = ∅ :=
  Set.eq_empty_of_forall_notMem (fun _ hx => hx.1.2 (full_ball h hr hi hx.2.1))

theorem deep_give (hx : UnitSet X) (h : DeepBalls X) (hr : B.rStar ≤ r)
    {i : Fin X.card} (hi : i ∈ deep X) (c : Index X) (hp : site X i ∈ points X c) :
    give hx r c (site X i) = pool hx c/(points X c).card := by
  rw [give,ite_eq_left hp,no_debit h hr hi,measureReal_empty,mul_zero,sub_zero]

theorem patch_eq (i : Fin X.card) :
    Cells.exposedArea X i = (surface X).real (skin {site X i}) := by
  have he : Cells.patch X i = clear X (site X i) := by
    ext x
    constructor
    · rintro ⟨⟨_,h⟩,hs⟩
      exact ⟨hs,fun q hq => (mem_sphere.mp hs).symm.trans_le (h q hq)⟩
    · rintro ⟨hs,h⟩
      exact ⟨⟨sphere_subset_closedBall hs,fun q hq => (mem_sphere.mp hs).trans_le (h q hq)⟩,hs⟩
  rw [Cells.exposedArea,Cells.area,he,Cells.H,measureReal_congr (clear_ae (site_mem i)),
    skin_single,surface,surfaceMeasure,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity),measureReal_restrict_apply isClosed_sphere.measurableSet]

theorem deep_share (hx : UnitSet X) (hl : (mesh X hx).Laws) (h : DeepBalls X)
    (hr : B.rStar ≤ r) {i : Fin X.card} (hi : i ∈ deep X) :
    tau*Cells.exposedArea X i ≤ ∑ c, (distribution hx r).share c i := by
  obtain ⟨c,hc⟩ := (one_valid (site_mem i)).index hx
  have hq : points X c = {site X i} := congrArg Prod.fst hc
  have hpos (k : Index X) (_ : k ∈ univ) : 0 ≤ give hx r k (site X i) := by
    by_cases hk : site X i ∈ points X k
    · rw [deep_give hx h hr hi k hk]
      have ht : 0 ≤ pool hx k :=
        (mul_nonneg (by linarith [tau_lower] : 0 ≤ tau)
          ((mesh X hx).exposed.nonneg k MeasurableSet.univ)).trans (hl.cells k)
      exact div_nonneg ht (by positivity)
    simp [give,hk]
  refine le_trans ?_ (single_le_sum hpos (mem_univ c))
  rw [deep_give hx h hr hi c (by simp [hq]),hq,card_singleton,Nat.cast_one,div_one,patch_eq]
  have ht := hl.cells c
  rw [area_eq,hc] at ht
  exact ht

theorem deep_score (hx : UnitSet X) (hl : (mesh X hx).Laws) (h : DeepBalls X)
    (hr : B.rStar ≤ r) (hu : r ≤ 3/4) {i : Fin X.card} (hi : i ∈ deep X) :
    b*kappa X (site X i) - B.excess r + tau*Cells.exposedArea X i ≤
      (distribution hx r).score i := by
  have hf : 0 ≤ factorR r := by
    unfold factorR
    exact mul_nonneg (mul_nonneg B.rho_pos.le pi_pos.le) (sq_nonneg _)
  exact le_trans (add_le_add le_rfl (deep_share hx hl h hr hi))
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hf
      (show 0 ≤ delta r by unfold delta; linarith)) (exterior_nn X i)))

end Sector
end Liu.Link
