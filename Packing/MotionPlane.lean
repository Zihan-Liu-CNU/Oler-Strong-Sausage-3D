module

public import Packing.AlignSeen
public import Oler.PowerIsoPay

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## MotionHull — Rigid motions preserve walls, wall-free interiors and model chambers -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Oler.Power
variable {V T : Finset Space} {m : Key} (g : Space ≃ᵢ Space)

theorem hull_back (V : Finset Space) : g ⁻¹' hull (V.image g) = hull V := by
  have he : g '' hull V = hull (V.image g) := by
    rw [hull,hull,Finset.coe_image]
    exact g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _
  rw [← he,Set.preimage_image_eq _ g.injective]

theorem wall_move (h : Wall Y S) : Wall (Y.image g) (S.image g) := by
  refine ⟨image_mono g h.1,by rw [card_image_of_injective _ g.injective,h.2.1],?_⟩
  intro a ha b hb hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  rw [map_sq]
  exact h.2.2 p hp q hq (fun he => hn (congrArg g he))

theorem free_move (h : x ∈ freeSpace Y) : g x ∈ freeSpace (Y.image g) := by
  intro hn
  obtain ⟨S,hs,hx⟩ := Set.mem_iUnion₂.mp hn
  have hw := wall_move g.symm (mem_filter.mp hs).2
  rw [back_image] at hw
  apply h
  refine Set.mem_iUnion₂.mpr ⟨S.image g.symm,mem_filter.mpr ⟨mem_powerset.mpr hw.1,hw⟩,?_⟩
  change x ∈ hull (S.image g.symm)
  have he := Set.ext_iff.mp (hull_back g (S.image g.symm)) x
  rw [show (S.image g.symm).image g = S from back_image g.symm S] at he
  exact he.mp hx

theorem model_move (H : Model V) : Nonempty (Model (V.image g)) := by
  refine ⟨⟨by rw [card_image_of_injective _ g.injective]; exact H.size,
    fun x => g (H.partner (g.symm x)),?_,?_⟩⟩
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    simpa only [g.symm_apply_apply,g.dist_eq] using H.close p hp
  intro a ha b hb hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  simpa only [g.symm_apply_apply,g.dist_eq] using H.lengths p hp q hq (fun he => hn (congrArg g he))

theorem room_move (h : V ∈ modelRooms Y) : V.image g ∈ modelRooms (Y.image g) := by
  obtain ⟨hs,⟨H⟩,hw,⟨a,ha⟩,hf⟩ := room_data h
  have hi : g ⁻¹' interior (hull (V.image g)) = interior (hull V) :=
    (g.toHomeomorph.preimage_interior _).trans (congrArg interior (hull_back g V))
  have hb : g ⁻¹' frontier (hull (V.image g)) = frontier (hull V) :=
    (g.toHomeomorph.preimage_frontier _).trans (congrArg frontier (hull_back g V))
  refine mem_filter.mpr ⟨mem_powerset.mpr (image_mono g hs),model_move g H,?_,
    ⟨g a,(Set.ext_iff.mp hi _).mpr ha⟩,?_⟩
  · intro b hb'
    obtain ⟨x,rfl⟩ := g.surjective b
    obtain ⟨S,hs,hx⟩ := hw x ((Set.ext_iff.mp hb _).mp hb')
    exact ⟨S.image g,wall_move g hs,(Set.ext_iff.mp (hull_back g S) _).mpr hx⟩
  intro b hb'
  obtain ⟨x,rfl⟩ := g.surjective b
  exact free_move g (hf ((Set.ext_iff.mp hi _).mp hb'))

theorem rooms_move (Y : Finset Space) :
    modelRooms (Y.image g) = (modelRooms Y).image (fun V => V.image g) := by
  ext S
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have hh := room_move g.symm h
    rw [back_image] at hh
    exact mem_image.mpr ⟨_,hh,back_image g.symm S⟩
  obtain ⟨V,hV,rfl⟩ := mem_image.mp h
  exact room_move g hV

end Liu.Fold.Align

/-! ## MotionGerm — Isometric transport of cone measures, clipped cones and finite barycenters -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Oler.Power
variable {V T : Finset Space} {m : Key} (g : Space ≃ᵢ Space)

theorem vol_back (F : Set Space) : volume.real F = volume.real (g ⁻¹' F) := by
  exact congrArg ENNReal.toReal ((vol_iso g).measure_preimage_emb
    g.toHomeomorph.toMeasurableEquiv.measurableEmbedding F).symm

theorem germs (p : Space) (F : Set Space) :
    volume.real (germ (g p) F) = volume.real (germ p (g ⁻¹' F)) := by
  have he : lin g ⁻¹' germ (g p) F = germ p (g ⁻¹' F) := by
    ext x
    simp only [germ,Set.mem_preimage,Set.mem_ofPred_eq,lin_add,(lin g).norm_map]
  rw [← he]
  exact congrArg ENNReal.toReal ((lin g).measurePreserving.measure_preimage_emb
    (lin g).toHomeomorph.toMeasurableEquiv.measurableEmbedding _).symm

theorem clips (hy : UnitSet Y) (hm : Valid Y m) (T V : Finset Space) (p : Space) :
    volume.real (Chamber.clipped (Y.image g) (V.image g) (T.image g) (g p) (act g m)) =
      volume.real (Chamber.clipped Y V T p m) := by
  have h : (act g m).1 = m.1.image g := rfl
  simp only [Chamber.clipped,h,image_subset_image_iff g.injective]
  split
  · rw [germs,Set.preimage_inter,hm.body_back g hy,hull_back]
  rfl

theorem center (hv : V.Nonempty) : avg (V.image g) = g (avg V) := by
  have hn : (V.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hv).ne'
  have eq (p : Space) : g p = lin g p + g 0 := by
    simpa using (lin_add g p 0 1).symm
  rw [avg,card_image_of_injective _ g.injective,sum_image g.injective.injOn,eq (avg V),avg]
  rw [sum_congr rfl (fun p (_ : p ∈ V) => eq p)]
  simp only [sum_add_distrib,sum_const,smul_add,map_smul,
    ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn]
  have hh : lin g (∑ p ∈ V, p) = ∑ p ∈ V, lin g p := _root_.map_sum (lin g) id V
  rw [hh]

end Liu.Fold.Align

/-! ## MotionSector — Pushforward of sector coefficients, masses and geometric measures by rigid motions -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Oler.Power
variable {V T : Finset Space} {m : Key} (g : Space ≃ᵢ Space)

theorem sector_move (hy : UnitSet Y) (hm : Valid Y m) (V : Finset Space) (p : Space) :
    sectorCoef (Y.image g) (V.image g) (act g m) (g p) = sectorCoef Y V m p := by
  have hc := clips g hy hm {p} V p
  rw [image_singleton] at hc
  rw [sectorCoef,sectorCoef,Chamber.corner,hc,Chamber.corner,
    ← image_erase g.injective,sum_image g.injective.injOn]
  congr 2
  apply sum_congr rfl
  intro q _
  have hq := clips g hy hm {p,q} V (avg {p,q})
  rw [image_insert,image_singleton] at hq
  rw [Chamber.side,Power.avg_iso,hq,Chamber.side,value,map_sq,value]

theorem coef_move (V : Finset Space) (p : Space) :
    actualCoef (V.image g) (g p) = actualCoef V p := by
  rw [actualCoef,actualCoef,Chamber.solid,germs,hull_back,Chamber.solid,
    ← image_erase g.injective,sum_image g.injective.injOn]
  congr 2
  apply sum_congr rfl
  intro q _
  rw [Chamber.dihedral,Power.avg_iso,germs,hull_back,Chamber.dihedral,value,map_sq,value]

theorem mass_move (V : Finset Space) :
    actualMass (V.image g) = actualMass V := by
  rw [actualMass,vol_back g,hull_back,sum_image g.injective.injOn,actualMass]
  simp only [coef_move]

theorem geo_move (hv : V.Nonempty) (hf : MeasurableSet F) :
    geometric (V.image g) F = geometric V (g ⁻¹' F) := by
  rw [geometric_eval _ hf,geometric_eval _ (hf.preimage g.continuous.measurable),
    Tet.term,Tet.term,sum_image g.injective.injOn,mass_move,center g hv,
    vol_back g,Set.preimage_inter,hull_back]
  simp only [coef_move,atom_iso g hf]

theorem core_move (hy : UnitSet Y) (hm : Valid Y m) (V : Finset Space) (hf : MeasurableSet F) :
    Split.core (Y.image g) (V.image g) (act g m) F = Split.core Y V m (g ⁻¹' F) := by
  rw [core_eval _ _ _ hf,core_eval _ _ _ (hf.preimage g.continuous.measurable),
    sum_image g.injective.injOn,vol_back g,Set.preimage_inter,Set.preimage_inter,
    hm.body_back g hy,hull_back]
  simp only [sector_move g hy hm,atom_iso g hf]

end Liu.Fold.Align

/-! ## MotionPiece — Spherical patches, normalized pieces and chamber corrections under isometries -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Oler.Power
variable {V T : Finset Space} {m : Key} (g : Space ≃ᵢ Space)

theorem init_move (hy : UnitSet Y) (hm : Valid Y m) (V : Finset Space) (hf : MeasurableSet F) :
    initial (Y.image g) (V.image g) (act g m) F = initial Y V m (g ⁻¹' F) := by
  have hi : g ⁻¹' interior (hull (V.image g)) = interior (hull V) :=
    (g.toHomeomorph.preimage_interior _).trans (congrArg interior (hull_back g V))
  have ht := hm.patch_iso g (hf.inter (isOpen_interior (s := hull (V.image g))).measurableSet)
  rw [Set.preimage_inter,hi] at ht
  unfold patchMass at ht
  rw [initial,initial,core_move g hy hm V hf,ht]

theorem piece_move (hy : UnitSet Y) (hm : Valid Y m) (V : Finset Space) (hf : MeasurableSet F) :
    normalizedPiece (Y.image g) (V.image g) (act g m) F = normalizedPiece Y V m (g ⁻¹' F) := by
  rw [normalizedPiece,normalizedPiece,init_move g hy hm V hf,
    init_move g hy hm V MeasurableSet.univ,Set.preimage_univ,hm.mark_iso g,atom_iso g hf]

variable (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus) (hy : UnitSet Y)
include hw hs

theorem correction_move (hv : V ∈ modelRooms Y) (Z : Set Space) (hf : MeasurableSet F) :
    correction (unit_image hy g) (V.image g) Z F = correction hy V (g ⁻¹' Z) (g ⁻¹' F) := by
  obtain ⟨H⟩ := (room_data hv).2.1
  have hn : V.Nonempty := card_pos.mp (by rcases H.size with h|h <;> omega)
  rw [correction_eval _ (Link.mesh_laws hw hs _) (room_move g hv) Z hf,
      correction_eval _ (Link.mesh_laws hw hs _) hv _ (hf.preimage g.continuous.measurable),
      pick_apply,pick_apply,center g hn,geo_move g hn hf,Set.mem_preimage,
      chamberKeys,chamberKeys,sum_filter,sum_filter,keys_iso g hy,sum_image (act_inj g).injOn]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have h := (mem_keys hy).mp hm
  rw [show (act g m).1 = m.1.image g from rfl, h.mark_iso g,piece_move g hy h V hf]
  simp only [image_subset_image_iff g.injective,Set.mem_preimage]

end Liu.Fold.Align

/-! ## MotionSelect — Isometric transport of selected signed measures and finite weights -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Oler.Power
variable {V T : Finset Space} {m : Key} (g : Space ≃ᵢ Space)
variable (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus) (hy : UnitSet Y)
include hw hs

theorem selected_move (hz : MeasurableSet U) (hf : MeasurableSet F) :
    selected (unit_image hy g) U F = selected hy (g ⁻¹' U) (g ⁻¹' F) := by
  have hi : Function.Injective (fun V : Finset Space => V.image g) :=
    Function.LeftInverse.injective (g := fun T : Finset Space => T.image g.symm) (back_image g)
  rw [selected_eq,selected_eq,move_all g hy hz,add_apply,add_apply,
    VectorMeasure.map_apply _ g.continuous.measurable hf,sums,sums,
    rooms_move,sum_image hi.injOn]
  exact congrArg (_ + ·) (sum_congr rfl fun _ h => correction_move g hw hs hy h U hf)

theorem weighted_move (w : Space → ℝ) (hf : MeasurableSet F) :
    weighted (unit_image hy g) w F = weighted hy (w ∘ g) (g ⁻¹' F) := by
  let P := sites Y ∪ (sites (Y.image g)).image g.symm
  have hp : sites (Y.image g) ⊆ P.image g := by
    intro p h
    exact mem_image.mpr ⟨g.symm p,mem_union_right _ (mem_image_of_mem _ h),g.apply_symm_apply _⟩
  rw [weighted_extend _ w hp,weighted_extend _ _ (show sites Y ⊆ P from subset_union_left),
    sum_image g.injective.injOn]
  refine sum_congr rfl fun p _ => ?_
  have he : g ⁻¹' ({g p} : Set Space) = {p} := by ext; simp [g.injective.eq_iff]
  rw [selected_move g hw hs hy (measurableSet_singleton _) hf,he]
  rfl

end Liu.Fold.Align

/-! ## MotionSides — Both reflected sets agree with the original packing deep in the interior -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


def opposite (f : Space ≃ᵢ Space) := turnLinear.toIsometryEquiv.trans f

theorem front (w : HalfPacking) (hp : 1/2 ≤ level p) : p ∈ w.Y ↔ p ∈ w.X := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hq with h|h
    · exact mem_image_of_mem _ h
    obtain ⟨q,hm,rfl⟩ := mem_image.mp h
    rw [level_loc] at hp
    change 1/2 ≤ -q.1 at hp
    linarith [w.far _ hm]
  intro h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  exact mem_image_of_mem _ (mem_union_left _ hq)

theorem back (w : HalfPacking) (hp : 1/2 ≤ level p) : turn p ∈ w.Y ↔ p ∈ w.X := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    rcases mem_union.mp hq with h|h
    · have h' := congrArg level he
      rw [level_turn,level_loc] at h'
      linarith [w.heights _ h]
    obtain ⟨q,hm,rfl⟩ := mem_image.mp h
    rw [← turn_loc] at he
    have hh : loc q = p := Function.Injective.eq_iff turnLinear.injective |>.mp he
    exact mem_image.mpr ⟨_,mem_union_right _ hm,hh⟩
  intro h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  rw [turn_loc]
  apply w.copy_in
  rw [level_loc] at hp
  exact (mem_union.mp hq).resolve_left fun h => (w.low _ h).2.not_ge hp

def Far (f : Space ≃ᵢ Space) (j : Grid) :=
  ∀ p, dist (f p) (point j) ≤ 12 → 1/2 ≤ level p

theorem faces (w : HalfPacking) (hx : w.X.image f = Y) (hh : Far f j) :
    SameWindow (w.Y.image f) Y (point j) ∧ SameWindow (w.Y.image (opposite f)) Y (point j) := by
  subst Y
  constructor <;> intro p hp <;> obtain ⟨q,rfl⟩ := f.surjective p
  · rw [Power.mem_image_iff,Power.mem_image_iff]
    exact front w (hh _ hp)
  have he : opposite f (turn q) = f q := congrArg f (turn_turn q)
  rw [Power.mem_image_iff f,← he,Power.mem_image_iff]
  exact back w (hh _ hp)

end Liu.Fold.Align

/-! ## MotionDeep — Folding the two interior branches gives twice the original measure -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


theorem near_branch (hh : Far f j) (p : Space) :
    weightAt f j p = fineWeight j (f p) + fineWeight j (opposite f p) := by
  have h (q : Space) (hq : level q ≤ 0) : fineWeight j (f q) = 0 := by
    by_contra hn
    have hq' := mem_closedBall.mp ((fine_in j).2.2 _ hn)
    linarith [hh q (by linarith)]
  change fineWeight j (f (Liu.Fold.fold p)) = _ + fineWeight j (f (turn p))
  rcases le_total 0 (level p) with hp|hp
  · rw [fold_right hp,h (turn p) (by rw [level_turn]; linarith),add_zero]
  rw [fold_left hp,h p hp,zero_add]

variable (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus) (hy : UnitSet Y)
include hw hs

theorem single (g : Space ≃ᵢ Space) (hx : UnitSet X)
    (he : SameWindow (X.image g) Y (point j)) (hf : MeasurableSet F)
    (hg : ∀ p, dist (g p) (point j) ≤ 10 → send f p = g p) :
    weighted hx (fineWeight j ∘ g) (send f ⁻¹' F) = weighted hy (fineWeight j) F := by
  let W := g.symm ⁻¹' (send f ⁻¹' F)
  have hw' : MeasurableSet W := (hf.preimage (send_meas f)).preimage g.symm.continuous.measurable
  have hh : g ⁻¹' W = send f ⁻¹' F := by ext; simp [W]
  have hc := Link.certified hw hs hy
  have ha := fine_agree _ (Link.certified hw hs (unit_image hx g)) hy hc he
  rw [← hh,← weighted_move g hw hs hx _ hw',ha]
  have hi : W ∩ closedBall (point j) 10 = F ∩ closedBall (point j) 10 := by
    ext x
    obtain ⟨p,rfl⟩ := g.surjective x
    exact and_congr_left fun h => by simp only [W,Set.mem_preimage,g.symm_apply_apply,
      hg _ (mem_closedBall.mp h)]
  rw [← weighted_local hy hc (fine_in j),
    VectorMeasure.restrict_apply _ measurableSet_closedBall hw',
    VectorMeasure.restrict_apply _ measurableSet_closedBall hf,hi]

theorem twice (w : HalfPacking) (hx : w.X.image f = Y) (hh : Far f j)
    (hf : MeasurableSet F) :
    weighted w.packingY (weightAt f j) (send f ⁻¹' F) = 2 * weighted hy (fineWeight j) F := by
  obtain ⟨hr,hl⟩ := faces w hx hh
  have ha := single (f := f) hw hs hy f w.packingY hr hf fun p hp => by
    rw [send,fold_right (by linarith [hh p (by linarith)])]
  have hb := single (f := f) hw hs hy (opposite f) w.packingY hl hf fun p hp => by
    change dist (f (turn p)) _ ≤ _ at hp
    have hm := hh (turn p) (by linarith)
    rw [level_turn] at hm
    rw [send,fold_left (by linarith)]
    rfl
  rw [two_mul,← ha]
  have he := hb.trans ha.symm
  conv_rhs => rhs; rw [← he]
  simp only [weighted_eval,near_branch hh,add_mul,sum_add_distrib,Function.comp_apply]

end Liu.Fold.Align

/-! ## MotionMixed — Zero net flux on overlaps of interior and boundary windows -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


theorem same_test {M N : LocalMark} (h : ∀ F, MeasurableSet F → testSet M F = testSet N F)
    (L : ℝ) (i : Grid) : M.test L i = N.test L i := by
  have he : M.plus + N.minus = N.plus + M.minus := by
    apply Measure.ext
    intro F hf
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (M.plus + N.minus).real F = (N.plus + M.minus).real F
    rw [measureReal_add_apply,measureReal_add_apply]
    have hh := h F hf
    unfold testSet at hh
    linarith
  have hh := congrArg (fun μ : Measure Space => ∫ p, hat L p i ∂μ) he
  rw [integral_add_measure (test_integrable ..) (test_integrable ..),
    integral_add_measure (test_integrable ..) (test_integrable ..)] at hh
  unfold Mark.test
  linarith

open Rim

def Deep (v : Atlas D Y L) (j : Grid) :=
  ∀ i ∈ activeGrid v j, ∀ p, dist p (point j) ≤ 12 → 1/2 ≤ v.depth i p

theorem deep_ball (v : Atlas D Y L) (hb : closedBall (point j) 13 ⊆ D) : Deep v j := by
  intro i _ p hp
  apply inner_bound (v.chart i).unit (v.chart i).lower (hb (mem_closedBall.mpr (by linarith : dist p _ ≤ 13)))
  intro q hq
  exact hb (mem_closedBall.mpr (by linarith [mem_closedBall.mp hq,dist_triangle q p (point j)]))


variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
  (hv : Regular v) (hj : j ∈ u.J) (he : u.ctl.e j ≤ 1)

include hv hj he in
theorem cancel_common
    (hc : ∀ i ∈ activeGrid v j, ∀ k ∈ activeGrid v j,
       ((v.windows k).gather j).test L k = ((v.windows i).gather j).test L k) : flux v j = 0 := by
  rcases (activeGrid v j).eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [compact_flux]
    change (∑ k ∈ activeGrid v j, _) = _
    rw [h,sum_empty]
  rw [subtract u v hv hj he hi]
  exact sum_eq_zero fun k hk => sub_eq_zero.mpr (hc i hi k hk)

include hv hj he in
theorem deep_zero (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hy : UnitSet Y) (hd : Deep v j) : flux v j = 0 := by
  have aux (i) (hi : i ∈ activeGrid v j) (F : Set Space) (hf : MeasurableSet F) :
      testSet ((v.windows i).gather j) F = 2 * weighted hy (fineWeight j) F := by
    obtain ⟨w,f,hx,hg,hq⟩ := gathered (hv.phys i)
    have hh : Far f j := fun p hp => (hd i hi (f p) hp).trans_eq (hg p)
    exact (hq j F hf).trans (twice hw hs hy w hx hh hf)
  exact cancel_common u v hv hj he fun i hi k hk =>
    same_test (fun F hf => (aux _ hk F hf).trans (aux _ hi F hf).symm) L k

include u in
theorem all_touch (hd : ¬ Deep v j) (hi : i ∈ activeGrid v j) : Touch (dilate K t) L i := by
  by_contra hn
  obtain ⟨hG,hr⟩ := mem_filter.mp hi
  exact hd (deep_ball v (Rim.core v u.closed hr hG hn (by linarith [v.large])))

end Liu.Fold.Align

/-! ## MotionPlane — Folded test integrals on the physical reflected packing -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


open Rim
variable (v : Atlas D Y L)
def project (i : Grid) := Flat.fold (v.chart i).x (v.chart i).n

theorem image_copy {w : HalfPacking} (hx : w.X.image f = Y)
    (hf : ∀ p, v.depth i (f p) = level p) : w.Y.image f = reflected v i := by
  have hh : Frame f (v.chart i).x (v.chart i).n := hf
  have he : Y.filter (fun p => 1/2 ≤ v.depth i p) = (w.G.image loc).image f := by
    conv_lhs => arg 2; rw [← hx]
    ext p
    simp only [mem_filter,HalfPacking.X,mem_image]
    constructor
    · rintro ⟨⟨_,⟨q,hq,rfl⟩,rfl⟩,hp⟩
      change 1/2 ≤ height (v.chart i).x (v.chart i).n _ at hp
      rw [hh,level_loc] at hp
      exact ⟨_,⟨q,(mem_union.mp hq).resolve_left (fun h => (w.low _ h).2.not_ge hp),rfl⟩,rfl⟩
    rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    refine ⟨⟨_,⟨q,mem_union_right _ hq,rfl⟩,rfl⟩,?_⟩
    change 1/2 ≤ height (v.chart i).x (v.chart i).n _
    rw [hh,level_loc]
    exact w.far q hq
  rw [Rim.reflected,he,HalfPacking.Y,image_union,image_union]
  conv_rhs => lhs;rw [← hx,HalfPacking.X]
  simp only [image_image,Function.comp_def,copy_eq hh (v.chart i).unit]

theorem reflected_fold (hf : ∀ p, v.depth i (f p) = level p) (p : Space) :
    project v i (f p) = send f p := by
  have hh : Frame f (v.chart i).x (v.chart i).n := hf
  rcases le_total 0 (level p) with hp|hp
  · rw [project,Flat.fold,hh,max_eq_right (by linarith : -level p ≤ 0),mul_zero,zero_smul,
      add_zero,send,fold_right hp]
  have he : f (turn p) = Flat.mirror (v.chart i).x (v.chart i).n (f p) := by
    simpa [turn,loc] using copy_eq hh (v.chart i).unit (Euclid.splitSpace p)
  rw [send,fold_left hp,he,project,Flat.fold,Flat.mirror,hh,
    max_eq_left (by linarith : 0 ≤ -level p),mul_neg,neg_smul,sub_eq_add_neg]

theorem projection (hv : Regular v) (i : Grid) :
    LipschitzWith 1 (project v i) := by
  obtain ⟨w,g,hx,hg,_⟩ := gathered (hv.phys i)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  obtain ⟨p,rfl⟩ := g.surjective x
  obtain ⟨q,rfl⟩ := g.surjective y
  rw [reflected_fold v hg,reflected_fold v hg,g.dist_eq,NNReal.coe_one,one_mul]
  exact send_short g _ _

def labels (i j : Grid) (p : Space) := fineWeight j (project v i p)

theorem physical_eval (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hv : Regular v) (i j : Grid) (hf : MeasurableSet F) :
    testSet ((v.windows i).gather j) F =
      weighted (separated_copies v i) (labels v i j) (project v i ⁻¹' F) := by
  obtain ⟨w,g,hx,hg,ht⟩ := gathered (hv.phys i)
  have hm := weighted_move g hw hs w.packingY (labels v i j)
    (hf.preimage (projection v hv i).continuous.measurable)
  have he : (labels v i j ∘ g) = weightAt g j := by
    funext p
    rw [Function.comp_apply,labels,reflected_fold v hg]
    rfl
  have hi : g ⁻¹' (project v i ⁻¹' F) = send g ⁻¹' F := by
    ext; simp only [Set.mem_preimage,reflected_fold v hg]
  rw [hi,he] at hm
  rw [ht j F hf,← hm]
  generalize_proofs hp hq
  exact (show ∀ (X : Finset Space) (h : UnitSet X), X = reflected v i →
    weighted h (labels v i j) (project v i ⁻¹' F) =
    weighted hq (labels v i j) (project v i ⁻¹' F) from
      fun X h e => by subst X; rfl) _ hp (image_copy v hx hg)

end Liu.Fold.Align
