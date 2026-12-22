module

public import Packing.CutCost

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## CutSelect — Exact change under regrouping for any set of marks -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


def pick (Z : Set Space) (z : Space) (ν : SM) : SM := if z ∈ Z then ν else 0

theorem pick_apply (Z : Set Space) (z : Space) (ν : SM) (F : Set Space) :
    pick Z z ν F = if z ∈ Z then ν F else 0 := by
  unfold pick;split <;> simp

def correction (V : Finset Space) (Z : Set Space) : SM :=
  pick Z (avg V) (geometric V) - ∑ i, pick Z ((mesh Y hy).mark i) (fragment hy V i)

def selected (Z : Set Space) : SM :=
  (∑ V ∈ modelRooms Y, pick Z (avg V) (geometric V)) +
  (∑ i, pick Z ((mesh Y hy).mark i) (residual hy (modelRooms Y) i)) +
    ∑ E ∈ (mesh Y hy).edges, pick Z (Mesh.edgeMark E) ((mesh Y hy).nuEdge E)

theorem selected_eq (Z : Set Space) :
    selected hy Z = (mesh Y hy).marked Z + ∑ V ∈ modelRooms Y, correction hy V Z := by
  have he (i) : pick Z ((mesh Y hy).mark i) (residual hy (modelRooms Y) i) =
      pick Z ((mesh Y hy).mark i) ((mesh Y hy).nuCell i) -
      ∑ V ∈ modelRooms Y, pick Z ((mesh Y hy).mark i) (fragment hy V i) := by
    by_cases h : (mesh Y hy).mark i ∈ Z <;> simp [pick,h,residual]
  unfold selected correction
  rw [sum_congr rfl (fun i _ => he i),sum_sub_distrib,
    sum_comm (s := univ) (t := modelRooms Y),sum_sub_distrib,Mesh.marked]
  unfold pick
  abel

theorem selected_zero (Z : Set Space) : selected hy Z Set.univ = 0 := by
  rw [selected_eq,add_apply,Mesh.marked_zero,zero_add,sums]
  apply sum_eq_zero
  intro V hv
  simp only [correction,sub_apply,pick_apply,geometric_zero,ite_self,sums,fragment_zero hy hv,
    sum_const_zero,sub_zero]

include hl in
theorem correction_bound (hv : V ∈ modelRooms Y) (Z : Set Space) (hf : MeasurableSet F) :
    |correction hy V Z F| ≤ 2*cap := by
  rw [correction,sub_apply,sums,two_mul]
  refine (abs_sub ..).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_))
  · rw [pick_apply]
    split
    · exact geometric_cost hy hl hv hf
    rw [abs_zero];exact cap_nn
  refine le_trans (sum_le_sum fun i _ => ?_) (fragment_sum hy hl hv hf)
  rw [pick_apply]
  split
  · exact le_rfl
  rw [abs_zero];exact abs_nonneg _

include hl in
theorem correction_far (hv : V ∈ modelRooms Y) (hz : Z ⊆ closedBall z 2)
    (hf : MeasurableSet F) (hn : ¬ dist (avg V) z ≤ 4) : correction hy V Z F = 0 := by
  have h₁ : avg V ∉ Z := fun h => hn (by linarith [mem_closedBall.mp (hz h)])
  rw [correction,sub_apply,pick_apply,ite_eq_right h₁,sums,zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro i _
  rw [pick_apply]
  split
  · rename_i hi
    by_contra h
    apply hn
    linarith [dist_triangle (avg V) ((mesh Y hy).mark i) z,
      fragment_location hy hl hv i hf h,mem_closedBall.mp (hz hi)]
  rfl

end Liu.Fold.Chamber.Split

/-! ## CutUniform — Number of affected chambers in a radius-two window and total variation after regrouping -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


def touching (Y : Finset Space) (z : Space) :=
  (modelRooms Y).filter (fun V => dist (avg V) z ≤ 4)

def countBound : ℕ := (Mesh.siteCap 3).choose 4 + (Mesh.siteCap 3).choose 6

include hy in
theorem count_rooms (z : Space) : (touching Y z).card ≤ countBound := by
  let T := Y.filter fun p => dist p z ≤ 2*3
  have ht : T.card ≤ Mesh.siteCap 3 := Mesh.site_bound hy (by norm_num) z
  have hh : touching Y z ⊆ T.powersetCard 4 ∪ T.powersetCard 6 := by
    intro V hv
    obtain ⟨hv,hz⟩ := mem_filter.mp hv
    obtain ⟨hs,⟨D⟩,_⟩ := room_data hv
    have h : V ⊆ T := fun p hp => mem_filter.mpr ⟨hs hp,by
      linarith [dist_triangle p (avg V) z,D.center hp]⟩
    rcases D.size with he|he
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨h,he⟩)
    exact mem_union_right _ (mem_powersetCard.mpr ⟨h,he⟩)
  refine (card_le_card hh).trans ((card_union_le ..).trans ?_)
  rw [card_powersetCard,card_powersetCard]
  exact Nat.add_le_add (Nat.choose_le_choose _ ht) (Nat.choose_le_choose _ ht)

def uniform := Mesh.markCap 32 + countBound * (2*cap)

theorem uniform_nn : 0 ≤ uniform :=
  add_nonneg (Mesh.markCap_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) cap_nn))

include hl in
theorem correction_total (hz : Z ⊆ closedBall z 2) (hf : MeasurableSet F) :
    |∑ V ∈ modelRooms Y, correction hy V Z F| ≤ countBound * (2*cap) := by
  rw [← sum_subset (show touching Y z ⊆ modelRooms Y from filter_subset ..)
    (fun V hv hn => correction_far hy hl hv hz hf (fun h => hn (mem_filter.mpr ⟨hv,h⟩)))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun V hv => correction_bound hy hl (mem_filter.mp hv).1 Z hf).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_rooms hy z)) (mul_nonneg (by norm_num) cap_nn)

variable (hc : (mesh Y hy).Certificate)
include hc

theorem selected_bound (hz : Z ⊆ closedBall z 2) (hf : MeasurableSet F) :
    |selected hy Z F| ≤ uniform := by
  rw [selected_eq,add_apply,sums]
  refine (abs_add_le ..).trans (add_le_add ?_ (correction_total hy (hc.laws hy) hz hf))
  exact (Power.regular hy).marked_bound (by norm_num) hy hc z
    (hz.trans (closedBall_subset_closedBall (by norm_num))) hf

theorem selected_variation (hz : Z ⊆ closedBall z 2) :
    (Raw.positive (selected hy Z)).real Set.univ + (Raw.negative (selected hy Z)).real Set.univ ≤
      2*uniform := by
  obtain ⟨i,hi,_,_,hp,hn⟩ := (selected hy Z).toJordanDecomposition_spec
  rw [Raw.positive,Raw.negative,hp,hn,
    SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ MeasurableSet.univ,
    SignedMeasure.toMeasureOfLEZero_real_apply _ _ _ MeasurableSet.univ,Set.inter_univ,Set.inter_univ]
  linarith only [(abs_le.mp (selected_bound hy hc hz hi)).2,
    (abs_le.mp (selected_bound hy hc hz hi.compl)).1]

end Liu.Fold.Chamber.Split

/-! ## CutRange — Mark supports and test bounds in radius-two windows after regrouping -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


theorem picked_local {ν : SM} (hz : Z ⊆ closedBall z 2) (hr : r ≤ 8)
    (he : ν.restrict (closedBall p r) = ν) (hf : MeasurableSet F) :
    pick Z p ν (F ∩ closedBall z 10) = pick Z p ν F := by
  unfold pick
  split
  · rename_i hp
    have ha : closedBall p r ⊆ closedBall z 10 := by
      intro y hy'
      rw [mem_closedBall]
      linarith [dist_triangle y p z,mem_closedBall.mp hy',mem_closedBall.mp (hz hp)]
    rw [← he,VectorMeasure.restrict_apply _ measurableSet_closedBall
        (hf.inter measurableSet_closedBall),
      VectorMeasure.restrict_apply _ measurableSet_closedBall hf,
      Set.inter_assoc,Set.inter_eq_self_of_subset_right ha]
  simp

variable (hc : (mesh Y hy).Certificate)

include hc in
theorem selected_local (hz : Z ⊆ closedBall z 2) :
    (selected hy Z).restrict (closedBall z 10) = selected hy Z := by
  apply VectorMeasure.ext
  intro F hf
  rw [VectorMeasure.restrict_apply _ measurableSet_closedBall hf]
  simp only [selected,add_apply,sums]
  congr 1
  · congr 1
    · exact sum_congr rfl fun V hv => picked_local hz (by norm_num : (2:ℝ) ≤ 8)
        (geometric_local (room_data hv).2.1.some) hf
    exact sum_congr rfl fun i _ => picked_local hz (by norm_num : (32:ℝ)/4 ≤ 8)
      (residual_local hy _ i) hf
  exact sum_congr rfl fun E _ => picked_local hz (by norm_num : (32:ℝ)/4 ≤ 8)
    ((Power.regular hy).edge_local (by norm_num) hc E) hf

def localGroup (hz : Z ⊆ closedBall z 2) : LocalMark :=
  localize (selected hy Z) z 10 (by norm_num) (selected_zero hy _) (selected_local hy hc hz)

theorem localGroup_eval (hz : Z ⊆ closedBall z 2) (hf : MeasurableSet F) :
    testSet (localGroup hy hc hz) F = selected hy Z F :=
  Raw.diff _ hf

def scaleBound := 2*uniform*(√3*10)

theorem scaleBound_nn : 0 ≤ scaleBound :=
  mul_nonneg (mul_nonneg (by norm_num) uniform_nn) (by positivity)

theorem localGroup_scale (hz : Z ⊆ closedBall z 2) :
    (localGroup hy hc hz).scale ≤ scaleBound :=
  mul_le_mul_of_nonneg_right (selected_variation hy hc hz) (by positivity : 0 ≤ √3*10)

theorem localGroup_test (hz : Z ⊆ closedBall z 2) {L : ℝ} (hL : 0 < L) (i : Grid) :
    |(localGroup hy hc hz).test L i| ≤ scaleBound / L := by
  let w := localGroup hy hc hz
  have h := w.small L hL w.q i w.r w.nn w.left w.right
  rw [← mul_div_assoc] at h
  exact h.trans (div_le_div_of_nonneg_right (localGroup_scale hy hc hz) hL.le)

end Liu.Fold.Chamber.Split

/-! ## CutMatch — Locally identical configurations induce the same closed chambers and clipping labels -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


variable {X : Finset Space}

def SameWindow (Y X : Finset Space) (z : Space) :=
  ∀ p, dist p z ≤ 12 → (p ∈ Y ↔ p ∈ X)

theorem SameWindow.swap (h : SameWindow Y X z) : SameWindow X Y z :=
  fun p hp => (h p hp).symm

theorem SameWindow.wall (h : SameWindow Y X z) (hw : Wall Y S)
    (hx : x ∈ hull S) (hd : dist x z ≤ 6) : Wall X S := by
  refine ⟨fun p hp => (h p ?_).mp (hw.1 hp),hw.2⟩
  have he : hull S ⊆ closedBall p 2 := by
    apply convexHull_min _ (convex_closedBall ..)
    intro q hq
    rw [mem_closedBall,dist_eq_norm]
    by_cases hn : q = p
    · simp [hn]
    linarith [hw.2.2 q hq p hp hn]
  linarith [dist_triangle_left p z x,mem_closedBall.mp (he hx)]

theorem SameWindow.rooms (h : SameWindow Y X z) : touching Y z ⊆ touching X z := by
  intro V hv
  obtain ⟨hv,hd⟩ := mem_filter.mp hv
  obtain ⟨hs,⟨D⟩,hw,hi,hf⟩ := room_data hv
  have he (p) (hp : p ∈ V) : dist p z ≤ 6 := by
    linarith [dist_triangle p (avg V) z,D.center hp]
  have hh : hull V ⊆ closedBall z 6 :=
    convexHull_min (fun p hp => mem_closedBall.mpr (he p hp)) (convex_closedBall ..)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (fun p hp =>
    (h p ((he p hp).trans (by norm_num))).mp (hs hp)),⟨D⟩,?_,hi,?_⟩,hd⟩
  · intro x hx
    obtain ⟨S,hw,hx'⟩ := hw x hx
    have hc : IsClosed (hull V) := (V.finite_toSet.isCompact_convexHull ℝ).isClosed
    exact ⟨S,h.wall hw hx' (mem_closedBall.mp (hh (hc.frontier_subset hx))),hx'⟩
  intro x hx
  refine free_iff.mpr fun S hS hx' => (free_iff.mp (hf hx)) S ?_ hx'
  exact h.swap.wall hS hx' (mem_closedBall.mp (hh (interior_subset hx)))

theorem SameWindow.inner (h : SameWindow Y X z) (hd : dist (avg V) z ≤ 4) :
    Agree Y X (avg V) :=
  fun p hp => h p (by linarith [dist_triangle p (avg V) z])

theorem key_near (D : Model V) (hv : k.1 ⊆ V) : Near (avg V) k :=
  fun _ hp => (D.center (hv hp)).trans (by norm_num)

include hy in
theorem key_sub (hx : UnitSet X) (D : Model V) (h : Agree Y X (avg V)) :
    chamberKeys Y V ⊆ chamberKeys X V := by
  intro k hk
  obtain ⟨hk,hv⟩ := mem_filter.mp hk
  have hn := key_near D hv
  exact mem_filter.mpr ⟨(mem_filter.mp (h.keys_sub hy hx (mem_filter.mpr ⟨hk,hn⟩))).1,hv⟩

end Liu.Fold.Chamber.Split

/-! ## CutKey — Zero-mass pieces expressed through labels, cells and spherical patches -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


def initial (Y V : Finset Space) (k : Key) (F : Set Space) : ℝ :=
  core Y V k F + tau*(surface Y).real ((F ∩ interior (hull V)) ∩ skin k.1)

def normalizedPiece (Y V : Finset Space) (k : Key) (F : Set Space) : ℝ :=
  initial Y V k F - initial Y V k Set.univ * atom (Power.mark k) F

theorem fragment_normal (hv : V ∈ modelRooms Y) (i : Fin (keys Y).card)
    (he : (idx Y i).1 ⊆ V) (hf : MeasurableSet F) :
    fragment hy V i F = normalizedPiece Y V (idx Y i) F := by
  let c := fraction Y V (idx Y i) * (mesh Y hy).bonus i Set.univ
  have h (U : Set Space) (hu : MeasurableSet U) :
      fragment hy V i U = initial Y V (idx Y i) U + c * atom (Power.mark (idx Y i)) U := by
    rw [fragment,ite_eq_left he,add_apply,add_apply,smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul,patch_eval hy V i hu,Pieces.part,part_apply
        (hu.inter isOpen_interior.measurableSet)]
    rfl
  have h₀ := h Set.univ MeasurableSet.univ
  rw [fragment_zero hy hv,atom_total,mul_one] at h₀
  rw [h F hf,show c = -initial Y V (idx Y i) Set.univ by linarith only [h₀],
    neg_mul,← sub_eq_add_neg]
  rfl

include hl in
theorem correction_eval (hv : V ∈ modelRooms Y) (Z : Set Space) (hf : MeasurableSet F) :
    correction hy V Z F = pick Z (avg V) (geometric V) F -
      ∑ k ∈ chamberKeys Y V, if Power.mark k ∈ Z then normalizedPiece Y V k F else 0 := by
  rw [correction,sub_apply,sums,chamberKeys,sum_filter,← sum_idx]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pick_apply]
  by_cases he : (idx Y i).1 ⊆ V
  · rw [ite_eq_left he,fragment_normal hy hv i he hf]
    rfl
  have h₀ := fragment_cost hy hl hv i hf
  rw [ite_eq_right he,abs_nonpos_iff] at h₀
  rw [ite_eq_right he,h₀,ite_self]

variable {X : Finset Space}

include hy in
theorem initial_match (hx : UnitSet X) (h : Agree Y X z) (hk : Valid Y k) (hn : Near z k)
    (V : Finset Space) (hf : MeasurableSet F) :
    initial Y V k F = initial X V k F := by
  have hw := hk.transfer (h.sub hk hn) (h.far hn)
  have hb : body Y k = body X k := Set.Subset.antisymm
    (hk.body_mono hx (h.sub hk hn) (h.far hn)) (hw.body_mono hy hk.data.1 (h.symm.far hn))
  have hc : ∀ p ∈ k.1, clear Y p = clear X p := by
    intro p hp
    exact Set.Subset.antisymm (clear_mono (fun q hq hnq => h.far hn q hq hnq p hp))
      (clear_mono (fun q hq hnq => h.symm.far hn q hq hnq p hp))
  have hd : core Y V k F = core X V k F := by
    simp only [core_eval _ _ _ hf,sectorCoef,corner,side,clipped,hb]
  rw [initial,initial,hd]
  by_cases hh : ∃ p, k.1 = {p}
  · obtain ⟨p,hp⟩ := hh
    have hmem : p ∈ k.1 := by simp [hp]
    rw [hp,patch_single (hk.data.1 hmem) (hf.inter isOpen_interior.measurableSet),
      patch_single (hw.data.1 hmem) (hf.inter isOpen_interior.measurableSet),hc p hmem]
  simp [skin_empty (not_exists.mp hh)]

end Liu.Fold.Chamber.Split

/-! ## CutAgree — Invariance of regrouped local signed measures under changes outside radius twelve -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


variable {X : Finset Space} (hx : UnitSet X) (hlx : (mesh X hx).Laws)
include hl hlx

theorem correction_match (h : SameWindow Y X z) (hv : V ∈ touching Y z)
    (Z : Set Space) (hf : MeasurableSet F) :
    correction hy V Z F = correction hx V Z F := by
  have hv' := (mem_filter.mp (h.rooms hv)).1
  obtain ⟨hv,hd⟩ := mem_filter.mp hv
  obtain ⟨D⟩ := (room_data hv).2.1
  have he := h.inner hd
  have hc := Finset.Subset.antisymm (key_sub hy hx D he) (key_sub hx hy D he.symm)
  rw [correction_eval hy hl hv Z hf,correction_eval hx hlx hv' Z hf,← hc]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hk,hs⟩ := mem_filter.mp hk
  have hm {U : Set Space} (hu : MeasurableSet U) := initial_match hy hx he ((mem_keys hy).mp hk) (key_near D hs) V hu
  rw [normalizedPiece,normalizedPiece,hm hf,hm MeasurableSet.univ]

omit hlx in
theorem near_eval (hz : Z ⊆ closedBall z 2) (hf : MeasurableSet F) :
    selected hy Z F = (mesh Y hy).marked Z F + ∑ V ∈ touching Y z, correction hy V Z F := by
  rw [selected_eq,add_apply,sums]
  congr 1
  exact (sum_subset (filter_subset ..) (fun V hv hn =>
    correction_far hy hl hv hz hf fun h => hn (mem_filter.mpr ⟨hv,h⟩))).symm

theorem selected_agree (h : SameWindow Y X z) (hz : Z ⊆ closedBall z 2) :
    selected hy Z = selected hx Z := by
  apply VectorMeasure.ext
  intro F hf
  have he : (mesh Y hy).marked Z = (mesh X hx).marked Z :=
    Raw.agree hx hy (z := z) (fun p hp => h p (by linarith)) hz
  rw [near_eval hy hl hz hf,near_eval hx hlx hz hf,he,
    ← Finset.Subset.antisymm h.rooms h.swap.rooms]
  exact congrArg (_ + ·) (sum_congr rfl fun _ hv => correction_match hy hl hx hlx h hv Z hf)

omit hl hlx in
theorem test_agree (cy : (mesh Y hy).Certificate) (cx : (mesh X hx).Certificate)
    (h : SameWindow Y X z) (hz : Z ⊆ closedBall z 2) (L : ℝ) (i : Grid) :
    (localGroup hy cy hz).test L i = (localGroup hx cx hz).test L i := by
  have he := selected_agree hy (cy.laws hy) hx (cx.laws hx) h hz
  change (∫ p, hat L p i ∂Raw.positive (selected hy Z)) -
    (∫ p, hat L p i ∂Raw.negative (selected hy Z)) =
    (∫ p, hat L p i ∂Raw.positive (selected hx Z)) -
    (∫ p, hat L p i ∂Raw.negative (selected hx Z))
  rw [he]

end Liu.Fold.Chamber.Split

/-! ## CutSites — Combining signed measures at the same location while retaining separate cell indices -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


def sites (Y : Finset Space) : Finset Space :=
  ((modelRooms Y).image avg ∪ (keys Y).image Power.mark) ∪ (critical Y).image Mesh.edgeMark

theorem pick_sum (P : Finset Space) (Z : Set Space) (hp : p ∈ P) (ν : SM) (F : Set Space) :
    (∑ x ∈ P, if x ∈ Z then pick {x} p ν F else 0) = pick Z p ν F := by
  rw [sum_eq_single_of_mem p hp,pick_apply,pick_apply,ite_eq_left (Set.mem_singleton _)]
  intro x _ hx
  simp [pick_apply,Ne.symm hx]

theorem selected_sum (Z : Set Space) (F : Set Space) :
    (∑ p ∈ sites Y, if p ∈ Z then selected hy {p} F else 0) = selected hy Z F := by
  simp only [selected,add_apply,sums,ite_add_zero,ite_sum_zero,sum_add_distrib]
  congr 1
  · congr 1
    · rw [sum_comm]
      exact sum_congr rfl fun V hv => pick_sum _ _ (mem_union_left _
        (mem_union_left _ (mem_image_of_mem avg hv))) _ _
    rw [sum_comm]
    refine sum_congr rfl fun i _ => pick_sum _ _ ?_ _ _
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem Power.mark
      ((mem_keys hy).mpr (idx_valid hy i))))
  rw [sum_comm]
  exact sum_congr rfl fun E he => pick_sum _ _ (mem_union_right _
    (mem_image_of_mem Mesh.edgeMark he)) _ _

theorem missing (hp : p ∉ sites Y) (F : Set Space) : selected hy {p} F = 0 := by
  rw [← selected_sum]
  exact sum_eq_zero fun _ hx => ite_eq_right (by rintro (rfl : _ = p);contradiction)

theorem selected_all (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    (∑ p ∈ sites Y, selected hy {p} F) =
      Oler.Local.count Y F - rho*volume.real F + (adjusted hy hl (modelRooms Y)).real F := by
  have h := selected_sum hy Set.univ F
  simp only [Set.mem_univ,ite_true] at h
  rw [h,balance hy hl (Finset.Subset.refl _) hf hb]
  simp only [selected,add_apply,sums,pick_apply,Set.mem_univ,ite_true,geometric_eval _ hf]

end Liu.Fold.Chamber.Split

/-! ## CutWeight — Uniform variation bounds for arbitrary local weights in [0,1] -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


def weighted (w : Space → ℝ) : SM := ∑ p ∈ sites Y, w p • selected hy {p}

theorem weighted_eval (w : Space → ℝ) (F : Set Space) :
    weighted hy w F = ∑ p ∈ sites Y, w p * selected hy {p} F := by
  simp only [weighted,sums,smul_apply,smul_eq_mul]

theorem weighted_zero (w : Space → ℝ) : weighted hy w Set.univ = 0 := by
  simp [weighted_eval,selected_zero]

variable {w : Space → ℝ}

def InBall (z : Space) (w : Space → ℝ) :=
  (∀ p, 0 ≤ w p) ∧ (∀ p, w p ≤ 1) ∧ ∀ p, w p ≠ 0 → p ∈ closedBall z 2

theorem majorize {a : Space → ℝ} {P : Finset Space} (hw : InBall z w)
    (ha : ∀ Z : Set Space, Z ⊆ closedBall z 2 →
      (∑ p ∈ P, if p ∈ Z then a p else 0) ≤ uniform) :
    ∑ p ∈ P, w p * a p ≤ uniform := by
  refine le_trans ?_ (ha {p | p ∈ closedBall z 2 ∧ 0 ≤ a p} (fun _ hp => hp.1))
  refine sum_le_sum fun p _ => ?_
  split
  · rename_i hp
    exact mul_le_of_le_one_left hp.2 (hw.2.1 p)
  rename_i hp
  by_cases h : w p = 0
  · simp [h]
  exact mul_nonpos_of_nonneg_of_nonpos (hw.1 p)
    (le_of_not_ge (fun hh => hp ⟨hw.2.2 p h,hh⟩))

variable (hc : (mesh Y hy).Certificate)
include hc

theorem weighted_bound (hw : InBall z w) (hf : MeasurableSet F) :
    |weighted hy w F| ≤ uniform := by
  rw [weighted_eval,abs_le']
  constructor
  · exact majorize hw fun Z hz => by
      rw [selected_sum]
      exact (abs_le.mp (selected_bound hy hc hz hf)).2
  rw [← sum_neg_distrib]
  simp only [← mul_neg]
  apply majorize hw
  intro Z hz
  have he (p : Space) : (if p ∈ Z then -selected hy {p} F else 0) =
      -(if p ∈ Z then selected hy {p} F else 0) := by split <;> simp
  simp only [he,sum_neg_distrib,selected_sum]
  exact (abs_le'.mp (selected_bound hy hc hz hf)).2

theorem weighted_variation (hw : InBall z w) :
    (Raw.positive (weighted hy w)).real Set.univ + (Raw.negative (weighted hy w)).real Set.univ ≤
      2*uniform := by
  obtain ⟨i,hi,_,_,hp,hn⟩ := (weighted hy w).toJordanDecomposition_spec
  rw [Raw.positive,Raw.negative,hp,hn,
    SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ MeasurableSet.univ,
    SignedMeasure.toMeasureOfLEZero_real_apply _ _ _ MeasurableSet.univ,Set.inter_univ,Set.inter_univ]
  linarith only [(abs_le.mp (weighted_bound hy hc hw hi)).2,
    (abs_le.mp (weighted_bound hy hc hw hi.compl)).1]

theorem weighted_local (hw : InBall z w) :
    (weighted hy w).restrict (closedBall z 10) = weighted hy w := by
  apply VectorMeasure.ext
  intro F hf
  rw [VectorMeasure.restrict_apply _ measurableSet_closedBall hf,weighted_eval,weighted_eval]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : w p = 0
  · simp [h]
  have he := selected_local hy hc (Set.singleton_subset_iff.mpr (hw.2.2 _ h))
  rw [← VectorMeasure.restrict_apply _ measurableSet_closedBall hf,he]

end Liu.Fold.Chamber.Split

/-! ## CutFine — Fine grid hats, regrouping and uniformly supported local marks -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


def fineWeight (j : Grid) (p : Space) := hat 1 p j

theorem fine_in (j : Grid) : InBall (Flat.point j) (fineWeight j) := by
  refine ⟨fun p => hat_nn ..,fun p => hat_le ..,?_⟩
  intro p hp
  have hd := Flat.hat_range (by norm_num : (0:ℝ) < 1)
    (lt_of_le_of_ne (hat_nn 1 p j) (Ne.symm hp))
  rw [mem_closedBall,dist_comm]
  simpa using hd

def fineSet (Y : Finset Space) := (sites Y).biUnion (cube 1)

variable {J : Finset Grid} (hc : (mesh Y hy).Certificate)

def fineMark (j : Grid) : LocalMark := localize (weighted hy (fineWeight j)) (Flat.point j) 10
  (by norm_num) (weighted_zero hy _) (weighted_local hy hc (fine_in j))

theorem fine_scale (j : Grid) : (fineMark hy hc j).scale ≤ scaleBound :=
  mul_le_mul_of_nonneg_right (weighted_variation hy hc (fine_in j)) (by positivity : 0 ≤ √3*10)

theorem fine_eval (j : Grid) (hf : MeasurableSet F) :
    testSet (fineMark hy hc j) F = ∑ p ∈ sites Y, hat 1 p j * selected hy {p} F := by
  exact (Raw.diff _ hf).trans (weighted_eval hy (fineWeight j) F)

theorem fine_balance (hj : fineSet Y ⊆ J) (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    ∑ j ∈ J, testSet (fineMark hy hc j) F =
      Oler.Local.count Y F - rho*volume.real F + (adjusted hy hl (modelRooms Y)).real F := by
  simp only [fine_eval hy hc _ hf]
  rw [sum_comm,← selected_all hy hl hf hb]
  refine sum_congr rfl fun p hp => ?_
  have hh : cube 1 p ⊆ J := fun _ hi => hj (mem_biUnion.mpr ⟨p,hp,hi⟩)
  rw [← sum_mul,hats hh,one_mul]

theorem weighted_extend {P : Finset Space} (w : Space → ℝ) (hs : sites Y ⊆ P) (F : Set Space) :
    weighted hy w F = ∑ p ∈ P, w p * selected hy {p} F := by
  rw [weighted_eval]
  exact sum_subset hs fun p _ hp => by rw [missing hy hp,mul_zero]

include hc in
theorem fine_agree {X : Finset Space} (hx : UnitSet X) (cx : (mesh X hx).Certificate)
    {j : Grid} (h : SameWindow Y X (Flat.point j)) :
    weighted hy (fineWeight j) = weighted hx (fineWeight j) := by
  apply VectorMeasure.ext
  intro F _
  rw [weighted_extend hy _ (subset_union_left (s₂ := sites X)),
    weighted_extend hx _ (subset_union_right (s₁ := sites Y))]
  refine sum_congr rfl fun p _ => ?_
  by_cases he : fineWeight j p = 0
  · simp [he]
  rw [selected_agree hy (hc.laws hy) hx (cx.laws hx) h
    (Set.singleton_subset_iff.mpr ((fine_in j).2.2 _ he))]

end Liu.Fold.Chamber.Split

/-! ## CutMeasure — Whole-space measure identity from local balance on finite cuts -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


variable {J : Finset Grid} (hc : (mesh Y hy).Certificate)

def credit (Y : Finset Space) := ∑ p ∈ Y, Measure.dirac p

instance finite_credit (Y : Finset Space) : IsFiniteMeasure (credit Y) :=
  Reflected.finite_sum Y Measure.dirac

theorem credit_real (Y : Finset Space) (hf : MeasurableSet F) :
    (credit Y).real F = Oler.Local.count Y F := by
  simp only [credit,Reflected.eval_sum,Oler.Local.count,sums,atom,
    Measure.toSignedMeasure_apply_measurable hf]

def budget (Y : Finset Space) (hy : UnitSet Y) (hl : (mesh Y hy).Laws) :=
  adjusted hy hl (modelRooms Y)

theorem budget_finite (hb : volume F ≠ ⊤) : budget Y hy hl F ≠ ⊤ := by
  let := collapsed_finite hy hl (modelRooms Y)
  rw [budget,adjusted,add_apply]
  exact ENNReal.add_ne_top.mpr ⟨rest_finite hy hl _ hb,measure_ne_top _ _⟩

def posSum (J : Finset Grid) (M : Grid → LocalMark) := ∑ j ∈ J, (M j).plus
def negSum (J : Finset Grid) (M : Grid → LocalMark) := ∑ j ∈ J, (M j).minus

instance finite_pos (J : Finset Grid) (M : Grid → LocalMark) : IsFiniteMeasure (posSum J M) :=
  Reflected.finite_sum J fun j => (M j).plus

instance finite_neg (J : Finset Grid) (M : Grid → LocalMark) : IsFiniteMeasure (negSum J M) :=
  Reflected.finite_sum J fun j => (M j).minus

theorem measure_balance (hj : fineSet Y ⊆ J) :
    posSum J (fineMark hy hc) + ENNReal.ofReal rho • (volume : Measure Space) =
      (negSum J (fineMark hy hc) + credit Y) + budget Y hy hl := by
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
  let M := fineMark hy hc
  suffices he : (posSum J M + ENNReal.ofReal rho • (volume : Measure Space)).real F =
      ((negSum J M + credit Y) + budget Y hy hl).real F by
    refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).mp he
    · rw [add_apply]; exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hv⟩
    rw [add_apply]; exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hd⟩
  rw [measureReal_add_apply (measure_ne_top _ _) hv,
    measureReal_add_apply (measure_ne_top _ _) hd,measureReal_add_apply,
    credit_real Y hf,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (show 0 ≤ rho by linarith [rho_bounds.1])]
  have hh := fine_balance hy hl hc hj hf hb
  simp only [testSet,sum_sub_distrib] at hh
  rw [posSum,negSum,Reflected.eval_sum,Reflected.eval_sum]
  unfold budget M
  linarith only [hh]

end Liu.Fold.Chamber.Split

/-! ## CutIntegral — Window identity with actual losses by integration against a coarse hat -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


variable {J : Finset Grid} (hc : (mesh Y hy).Certificate) {L : ℝ}

theorem credit_hat (Y : Finset Space) (L : ℝ) (i : Grid) :
    (∫ p, hat L p i ∂credit Y) = ∑ p ∈ Y, hat L p i := by
  rw [credit,integral_finsetSum_measure (fun p _ => test_integrable L i (Measure.dirac p))]
  simp only [integral_dirac]

theorem net_hat (M : Grid → LocalMark) (J : Finset Grid) (L : ℝ) (i : Grid) :
    (∫ p, hat L p i ∂posSum J M) - (∫ p, hat L p i ∂negSum J M) =
      ∑ j ∈ J, (M j).test L i := by
  rw [posSum,negSum,integral_finsetSum_measure (fun j _ => test_integrable L i (M j).plus),
    integral_finsetSum_measure (fun j _ => test_integrable L i (M j).minus),← sum_sub_distrib]
  rfl

theorem fine_integral (hj : fineSet Y ⊆ J) (hL : 0 < L) (i : Grid) :
    Integrable (fun p => hat L p i) (budget Y hy hl) ∧
    ∑ j ∈ J, (fineMark hy hc j).test L i =
      (∑ p ∈ Y, hat L p i) - rho*(∫ p, hat L p i) + ∫ p, hat L p i ∂budget Y hy hl := by
  have he := measure_balance hy hl hc hj
  let M := fineMark hy hc
  have h₁ := test_integrable L i (posSum J M)
  have h₂ := test_integrable L i (negSum J M)
  have h₃ := test_integrable L i (credit Y)
  have h₄ := (Flat.hat_integrable hL i).smul_measure
    (ENNReal.ofReal_ne_top (r := rho))
  have h₅ : Integrable (fun p => hat L p i) (budget Y hy hl) := by
    apply (h₁.add_measure h₄).mono_measure
    rw [he]
    exact Measure.le_add_left le_rfl
  have hi := congrArg (fun μ : Measure Space => ∫ p, hat L p i ∂μ) he
  rw [integral_add_measure h₁ h₄,integral_add_measure (h₂.add_measure h₃) h₅,
    integral_add_measure h₂ h₃,integral_smul_measure,
    ENNReal.toReal_ofReal (show 0 ≤ rho by linarith [rho_bounds.1]),smul_eq_mul,credit_hat] at hi
  refine ⟨h₅,?_⟩
  rw [← net_hat]
  linarith only [hi]

include hl in
theorem fine_window (hj : fineSet Y ⊆ J) (hL : 0 < L) (i : Grid) :
    ∃ d : ℝ, 0 ≤ d ∧ ∑ j ∈ J, (fineMark hy hc j).test L i =
      (∑ p ∈ Y, hat L p i) - √2*(∫ p, hat L p i) + d := by
  have hi := (fine_integral hy hl hc hj hL i).2
  exact ⟨∫ p, hat L p i ∂budget Y hy hl,integral_nonneg (fun _ => hat_nn ..),hi⟩

end Liu.Fold.Chamber.Split

/-! ## FoldPlane — Folding reflected half-spaces to one side with zero volume on the separating plane -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Oler.Edge Oler.Circular

def upperHalf : Set Space := {p | 0 ≤ level p}

theorem upperHalf_meas : MeasurableSet upperHalf :=
  (isClosed_le continuous_const level_continuous).measurableSet

theorem fold_lipschitz : LipschitzWith 1 fold := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    fold,fold,loc_sq,← Euclid.split_sq,d2,d2]
  apply add_le_add _ le_rfl
  rw [sq_le_sq]
  exact abs_abs_sub_abs_le_abs_sub (Euclid.splitSpace x).1 (Euclid.splitSpace y).1

theorem fold_right (hp : 0 ≤ level p) : fold p = p := by
  simp [fold,abs_of_nonneg (show 0 ≤ (Euclid.splitSpace p).1 from hp),loc]

theorem fold_left (hp : level p ≤ 0) : fold p = turn p := by
  simp [fold,abs_of_nonpos (show (Euclid.splitSpace p).1 ≤ 0 from hp),Oler.turn,mirror]

theorem plane_null : volume {p | level p = 0} = 0 := by
  have hm : MeasurableSet {p | level p = 0} := (isClosed_eq level_continuous continuous_const).measurableSet
  rw [← Slicing.loc_preserving.measure_preimage hm.nullMeasurableSet]
  have he : loc ⁻¹' {p | level p = 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set Plane) := by
    ext p
    simp [level_loc]
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]

theorem fold_volume : (volume : Measure Space).map fold =
    volume.restrict upperHalf + volume.restrict upperHalf := by
  apply Measure.ext
  intro A ha
  have hh := ha.inter upperHalf_meas
  have h₀ : fold ⁻¹' A = (A ∩ upperHalf) ∪ turn ⁻¹' (A ∩ upperHalf) := by
    ext p
    change fold p ∈ A ↔ (p ∈ A ∧ 0 ≤ level p) ∨ (turn p ∈ A ∧ 0 ≤ level (turn p))
    rw [level_turn]
    constructor
    · intro hp
      rcases le_total 0 (level p) with h|h
      · exact Or.inl ⟨fold_right h ▸ hp,h⟩
      exact Or.inr ⟨fold_left h ▸ hp,neg_nonneg.mpr h⟩
    rintro (⟨hp,h⟩|⟨hp,h⟩)
    · rwa [fold_right h]
    rwa [fold_left (neg_nonneg.mp h)]
  have hd : AEDisjoint volume (A ∩ upperHalf) (turn ⁻¹' (A ∩ upperHalf)) := by
    apply measure_mono_null _ plane_null
    intro p hp
    have hh' : 0 ≤ level (turn p) := hp.2.2
    rw [level_turn] at hh'
    exact le_antisymm (neg_nonneg.mp hh') hp.1.2
  rw [Measure.map_apply fold_lipschitz.continuous.measurable ha,h₀,
    measure_union₀ (hh.preimage turn_volume.measurable).nullMeasurableSet hd,
    turn_volume.measure_preimage hh.nullMeasurableSet,add_apply,Measure.restrict_apply ha]

end Liu.Fold.Chamber.Split

/-! ## FoldMarks — Preservation of zero mass, support radius and total variation bounds under folding -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


theorem fold_total (μ : Measure Space) : (μ.map fold).real Set.univ = μ.real Set.univ := by
  rw [measureReal_def,Measure.map_apply fold_lipschitz.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ,measureReal_def]

theorem fold_ae {μ : Measure Space} (h : ∀ᵐ x ∂μ, dist x z ≤ r) :
    ∀ᵐ x ∂μ.map fold, dist x (fold z) ≤ r := by
  apply (ae_map_iff fold_lipschitz.continuous.measurable.aemeasurable
    (show MeasurableSet {x | dist x (fold z) ≤ r} from measurableSet_closedBall)).mpr
  filter_upwards [h] with p hp
  exact (fold_lipschitz.dist_le_mul p z).trans (by simpa using hp)

def foldMark (M : LocalMark) : LocalMark where
  plus := M.plus.map fold
  minus := M.minus.map fold
  fp := inferInstance
  fm := inferInstance
  zero := by rw [fold_total,fold_total,M.zero]
  q := fold M.q
  r := M.r
  nn := M.nn
  left := fold_ae M.left
  right := fold_ae M.right

theorem fold_scale (M : LocalMark) : (foldMark M).scale = M.scale := by
  simp only [LocalMark.scale,foldMark,fold_total]

theorem push_sum {α : Type} (P : Finset α) (g : α → Measure Space) :
    (∑ i ∈ P, g i).map fold = ∑ i ∈ P, (g i).map fold := by
  apply Measure.ext
  intro A ha
  simp only [Measure.map_apply fold_lipschitz.continuous.measurable ha,_root_.sum_apply]

variable {J : Finset Grid} (hc : (mesh Y hy).Certificate)

def folded (j : Grid) := foldMark (fineMark hy hc j)

theorem folded_scale (j : Grid) : (folded hy hc j).scale ≤ scaleBound :=
  (fold_scale _).trans_le (fine_scale hy hc j)

theorem folded_measure (hj : fineSet Y ⊆ J) :
    posSum J (folded hy hc) + ENNReal.ofReal rho •
      (volume.restrict upperHalf + volume.restrict upperHalf) =
      (negSum J (folded hy hc) + (credit Y).map fold) + (budget Y hy hl).map fold := by
  have he := congrArg (Measure.map fold) (measure_balance hy hl hc hj)
  have hm := fold_lipschitz.continuous.measurable
  rw [Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable,fold_volume,
    Measure.map_add _ _ hm,Measure.map_add _ _ hm,posSum,negSum,push_sum,push_sum] at he
  exact he

end Liu.Fold.Chamber.Split
