module

public import Packing.SphereResult

/-! ## WallCone — Exposed area, cone volume and one-site score on each component -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter
variable {Y S T : Finset Space} {p q u v w x y z : Space} {d r : ℝ} {a b : Space → ℝ}


open Oler.Rays
open scoped Pointwise ENNReal
variable {U : Set Space}

def directionsIn (Y : Finset Space) (p : Space) (U : Set Space) :=
  sky Y p ∩ onSphere p R ⁻¹' U

theorem angular_piece (hp : p ∈ Y) (hu : MeasurableSet U) :
    (surface Y).real (sphere p R ∩ U) = 4*π*R^2*angular.real (directionsIn Y p U) := by
  have he : onSphere p R '' directionsIn Y p U = clear Y p ∩ U := by
    rw [directionsIn,Set.image_inter_preimage,sky_image]
  have he' : clear Y p ∩ U =ᵐ[μH[2]] (sphere p R ∩ U) ∩ frontier (covered Y) := by
    filter_upwards [clear_ae hp] with x hx
    simp only [Set.mem_inter_iff] at hx ⊢;tauto
  rw [surface,surfaceMeasure,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity),
    measureReal_restrict_apply (isClosed_sphere.measurableSet.inter hu),
    ← measureReal_congr he',← he]
  exact scaled_area p Rpos (fun _ h => h.1.1)

theorem ray_equiv (hy : UnitSet Y) (hp : p ∈ Y) (hu : U ∈ labels hy p)
    (hx : x+p ∈ region Y {p}) (hn : x ≠ 0) :
    x+p ∈ U ↔ onSphere p R (direction x) ∈ U := by
  obtain ⟨hb,he⟩ := ray_forward hx (by simpa using hn)
  rw [add_sub_cancel_right] at he
  rw [mem_ball,dist_eq_norm,add_sub_cancel_right] at hb
  let z := onSphere p R (direction x)
  have hz : z ∈ clear Y p := he.2
  have hr := radial_room hy hp hz (div_pos (norm_pos_iff.mpr hn) Rpos) ((div_le_one Rpos).mpr hb.le)
  rw [show (‖x‖/R) • (z-p) = x by
    unfold z onSphere;rw [add_sub_cancel_right,smul_smul,div_mul_cancel₀ _ Rpos.ne',radial_id]] at hr
  have hh : z ∈ room Y z := mem_connectedComponentIn (clear_free hy hz)
  have h := (label_iff hy).mp hu
  constructor
  · intro h';rw [(room_unique h h').trans (connectedComponentIn_eq hr).symm];exact hh
  intro h';rw [room_unique h h'];exact hr

theorem one_restrict (hy : UnitSet Y) (hp : p ∈ Y) (hu : U ∈ labels hy p) :
    (fun x => x+p) ⁻¹' (region Y {p} ∩ U) =ᵐ[volume]
    R • (direction ⁻¹' directionsIn Y p U ∩ ball (0:Space) 1) := by
  have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff];simp
  filter_upwards [hn,one_ae hy hp] with x hx he
  change (x+p ∈ region Y {p} ∧ x+p ∈ U) ↔ _
  constructor
  · rintro ⟨hr,hu'⟩
    have hh := (ray_equiv hy hp hu hr hx).mp hu'
    obtain ⟨y,⟨hy',hb⟩,rfl⟩ := he.mp hr
    rw [direction_smul _ Rpos] at hh
    exact ⟨y,⟨⟨hy',hh⟩,hb⟩,rfl⟩
  rintro ⟨y,⟨⟨hy',hh⟩,hb⟩,rfl⟩
  have hr := he.mpr ⟨y,⟨hy',hb⟩,rfl⟩
  refine ⟨hr,(ray_equiv hy hp hu hr hx).mpr ?_⟩
  rw [direction_smul _ Rpos];exact hh

theorem piece_volume (hy : UnitSet Y) (hp : p ∈ Y) (hu : U ∈ labels hy p) :
    volume.real (region Y {p} ∩ U) = R*(surface Y).real (sphere p R ∩ U)/3 := by
  have he := measure_congr (one_restrict hy hp hu)
  have hm : MeasurableSet (directionsIn Y p U) := (sky_meas ..).inter
    ((show Continuous (onSphere p R) by unfold onSphere;fun_prop).measurable (room_meas hy hu))
  rw [measure_preimage_add_right,Measure.addHaar_smul_of_nonneg _ Rpos.le,
    finrank_euclideanSpace_fin] at he
  rw [angular_piece hp (room_meas hy hu),angular_real hm,measureReal_def,he,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg Rpos.le _),measureReal_def]
  field_simp

theorem piece_score (hy : UnitSet Y) (hp : p ∈ Y) (hu : U ∈ labels hy p) :
    rho*volume.real (region Y {p} ∩ U) -
      (1+12*Oler.b)/(4*π) * (4*π*angular.real (directionsIn Y p U)) =
      tau*(surface Y).real (sphere p R ∩ U) := by
  rw [piece_volume hy hp hu,tau,angular_piece hp (room_meas hy hu)]
  have hr := Rpos
  field_simp

end Liu.Fold.Chamber
end
end

/-! ## WallTrace — Separation of multi-site cells from walls with supporting sites in the component closure -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


def Generic (Y : Finset Space) (x : Space) :=
  ∀ S ∈ walls Y, x ∉ affineSpan ℝ (S : Set Space)

theorem generic_ae (Y : Finset Space) : ∀ᵐ x ∂volume, Generic Y x := by
  apply (eventually_all_finset _).mpr
  intro S h
  have hh := (mem_filter.mp h).2.2.1
  have hn : affineSpan ℝ (S : Set Space) ≠ ⊤ := by
    have hl := finrank_vectorSpan_range_le ℝ (fun u : ↥S => (u:Space))
      (n := S.card - 1) (by rw [Fintype.card_coe];omega)
    have he : Set.range (fun u : ↥S => (u:Space)) = (S : Set Space) := by
      ext x
      exact ⟨by rintro ⟨u,rfl⟩; exact u.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
    intro ht
    rw [he,← direction_affineSpan,ht,AffineSubspace.direction_top,finrank_top,
      finrank_euclideanSpace_fin] at hl
    omega
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_affineSubspace volume _ hn

theorem Generic.free (h : Generic Y x) : x ∈ freeSpace Y :=
  free_iff.mpr fun S hs hx => h S (mem_filter.mpr ⟨mem_powerset.mpr hs.1,hs⟩)
    (convexHull_subset_affineSpan _ hx)

theorem Generic.segment (h : Generic Y x) (hy : UnitSet Y)
    (hx : x ∈ region Y T) (ho : o ∈ convexHull ℝ (T : Set Space))
    (hr : 0 < r) (hr' : r ≤ 1) : r • (x-o)+o ∈ freeSpace Y := by
  rcases hr'.eq_or_lt with he|hl
  · simpa [he] using h.free
  obtain ⟨_,z,a,ha,rfl⟩ := hx
  have hn : (supp Y a).Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh] at ho;simp at ho
  obtain ⟨b,hb,hsub⟩ := (ha.1.empty hn).hull ho
  obtain ⟨c,hc,he⟩ := ha.1.mix hb hsub hr hl
  apply free_iff.mpr
  intro S hs hx
  have hm := (hs.pin hy hx hc).2
  rw [he] at hm
  have hu : convexHull ℝ (S : Set Space) ⊆ (affineSpan ℝ (S : Set Space) : Set Space) :=
    convexHull_subset_affineSpan _
  have ho' := hu (convexHull_mono (coe_subset.mpr hm) ho)
  have hh := (affineSpan ℝ (S : Set Space)).smul_vsub_vadd_mem r⁻¹ (hu hx) ho' ho'
  change r⁻¹ • ((r • (x-o)+o)-o)+o ∈ affineSpan ℝ (S : Set Space) at hh
  rw [add_sub_cancel_right,inv_smul_smul₀ hr.ne',sub_add_cancel] at hh
  exact h S (mem_filter.mpr ⟨mem_powerset.mpr hs.1,hs⟩) hh

theorem Generic.in_room (h : Generic Y x) (hy : UnitSet Y)
    (hx : x ∈ region Y T) (ho : o ∈ convexHull ℝ (T : Set Space))
    (hr : 0 < r) (hr' : r ≤ 1) : r • (x-o)+o ∈ room Y x := by
  let f := fun t : ℝ => t • (x-o)+o
  have hh : IsPreconnected (f '' Set.Ioc 0 1) := isPreconnected_Ioc.image _
    (show Continuous f by unfold f;fun_prop).continuousOn
  have h₁ : x ∈ f '' Set.Ioc 0 1 := ⟨1,⟨zero_lt_one,le_rfl⟩,by simp [f]⟩
  refine hh.subset_connectedComponentIn h₁ ?_ (Set.mem_image_of_mem f ⟨hr,hr'⟩)
  rintro _ ⟨t,ht,rfl⟩
  exact h.segment hy hx ho ht.1 ht.2

theorem Generic.support (h : Generic Y x) (hy : UnitSet Y) (hx : x ∈ region Y T) :
    convexHull ℝ (T : Set Space) ⊆ closure (room Y x) := by
  intro o ho
  have ht : Tendsto (fun t : ℝ => t • (x-o)+o) (𝓝[>] 0) (𝓝 o) := by
    have hc : Continuous (fun t : ℝ => t • (x-o)+o) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact subset_closure (h.in_room hy hx ho ht.1 ht.2.le)

theorem trace (hy : UnitSet Y) (hk : Valid Y k) :
    ∀ᵐ x ∂volume, x ∈ body Y k → convexHull ℝ (k.1 : Set Space) ⊆ closure (room Y x) := by
  filter_upwards [generic_ae Y,hk.ae_region hy] with x h hx hh
  exact h.support hy (hx hh)

end Liu.Fold.Chamber
end
end

/-! ## WallLabels — No extra centers in a nearly regular model and only vertex labels inside closed walls -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


def hull (V : Finset Space) := convexHull ℝ (V : Set Space)
def Walled (Y V : Finset Space) :=
  ∀ x ∈ frontier (hull V), ∃ S, Wall Y S ∧ x ∈ hull S

theorem Model.no_extra (D : Model V) (hy : UnitSet Y) (hs : V ⊆ Y) (hz : z ∈ Y)
    (hm : z ∈ hull V) : z ∈ V := by
  by_contra hn
  obtain ⟨a,ha,h₁,h₂⟩ := Finset.mem_convexHull'.mp hm
  have h₃ : ∑ q ∈ V, a q • (q-z) = 0 := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,h₂,h₁,one_smul,sub_self]
  have h₄ : ∀ p ∈ V, 1 ≤ ‖p-z‖^2 := fun p hp => hy (hs hp) hz (by rintro rfl;contradiction)
  have hl : ∀ p ∈ V, a p ≤ 0.01 := by
    intro p hp
    have h : ∑ q ∈ V, ((if p = q then a p else 0)-0.01*a q) ≤
        ∑ q ∈ V, ⟪a q • (q-z),p-z⟫ := by
      refine sum_le_sum fun q hq => ?_
      rw [real_inner_smul_left]
      by_cases he : p = q
      · rw [← he,ite_eq_left rfl,real_inner_self_eq_norm_sq]
        nlinarith [ha p hp,h₄ p hp]
      have hd : ‖q-p‖ ≤ 1.417 := by
        rcases D.ranges hq hp (Ne.symm he) with h|h <;> linarith
      have hh : -0.01 ≤ ⟪q-z,p-z⟫ := by
        have hm := pow_le_pow_left₀ (norm_nonneg _) hd 2
        linarith only [hm,h₄ q hq,h₄ p hp,squared q z p]
      rw [ite_eq_right he]
      linarith only [mul_le_mul_of_nonneg_left hh (ha _ hq)]
    rw [sum_sub_distrib,sum_ite_eq,ite_eq_left hp,← mul_sum,h₁,← sum_inner,h₃,inner_zero_left] at h
    linarith
  have hh := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,h₁] at hh
  rcases D.size with h|h <;> rw [h] at hh <;> norm_num at hh

theorem Walled.bound (hw : Walled Y V) (hx : x ∈ hull V) (hf : x ∈ freeSpace Y) :
    closure (room Y x) ⊆ hull V := by
  have hc : IsClosed (hull V) := V.finite_toSet.isClosed_convexHull ℝ
  have hh : room Y x ⊆ interior (hull V) ∪ (hull V)ᶜ := by
    intro y hy
    by_cases hn : y ∈ hull V
    · left;by_contra h
      obtain ⟨S,hs,hm⟩ := hw y ⟨subset_closure hn,h⟩
      exact free_iff.mp (connectedComponentIn_subset _ _ hy) _ hs hm
    exact Or.inr hn
  rcases isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior hc.isOpen_compl
      (Set.disjoint_left.mpr fun _ h h' => h' (interior_subset h)) hh with h|h
  · exact closure_minimal (h.trans interior_subset) hc
  exact False.elim (h (mem_connectedComponentIn hf) hx)

def chamberKeys (Y V : Finset Space) := (keys Y).filter fun k => k.1 ⊆ V

theorem Model.labels (D : Model V) (hy : UnitSet Y) (hs : V ⊆ Y) (hw : Walled Y V)
    (hk : Valid Y k) :
    ∀ᵐ x ∂volume, x ∈ body Y k → x ∈ hull V → k.1 ⊆ V := by
  filter_upwards [generic_ae Y, trace hy hk] with x h h' hx hv p hp
  exact D.no_extra hy hs (hk.data.1 hp)
    (hw.bound hv h.free (h' hx (subset_convexHull ℝ _ hp)))

theorem Model.tile (D : Model V) (hy : UnitSet Y) (hs : V ⊆ Y) (hw : Walled Y V) :
    (⋃ k ∈ chamberKeys Y V, body Y k ∩ hull V) =ᵐ[volume] hull V ∩ covered Y := by
  have hh : ∀ᵐ x ∂volume, ∀ k ∈ keys Y, x ∈ body Y k → x ∈ hull V → k.1 ⊆ V :=
    (eventually_all_finset _).mpr fun k hk => D.labels hy hs hw ((mem_keys hy).mp hk)
  filter_upwards [hh,typical_ae Y] with x hl ht
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨k,hk,hb,hv⟩
    exact ⟨hv,((mem_keys hy).mp (mem_filter.mp hk).1).subset hb⟩
  rintro ⟨hv,hc⟩
  obtain ⟨k,hk,hb⟩ := ht.hit hy hc
  have hm := (mem_keys hy).mpr hk
  exact ⟨k,mem_filter.mpr ⟨hm,hl k hm hb hv⟩,hb,hv⟩

end Liu.Fold.Chamber
end
end

/-! ## WallFan — Tangent cones of clipped power diagrams and geometric angles of polyhedra -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


theorem germ_inter (ha : Stable o Q) (hb : Stable o U) :
    germ o (Q ∩ U) = germ o Q ∩ germ o U := by
  ext x
  constructor
  · rintro ⟨hx,t,ht,h₁,h₂⟩
    exact ⟨⟨hx,t,ht,h₁⟩,hx,t,ht,h₂⟩
  rintro ⟨h₁,h₂⟩
  obtain ⟨n,hn⟩ := ((ha.eventually h₁).and (hb.eventually h₂)).exists
  exact ⟨h₁.1,step n,step_pos n,hn⟩

/-- Recompute tangent cones on the intersection of a power cell with the convex hull. -/
def clipped (Y V T : Finset Space) (o : Space) (k : Key) :=
  if T ⊆ k.1 then germ o (body Y k ∩ hull V) else ∅

theorem clipped_eq (hy : UnitSet Y) (hb : Base Y T o) (ho : o ∈ hull V) (hk : Valid Y k) :
    clipped Y V T o k = fan Y T o k ∩ germ o (hull V) := by
  unfold clipped fan
  split_ifs with hs
  · exact germ_inter (hb.stable hy hk hs) (stable_convex ho (convex_convexHull ..))
  simp

theorem hull_meas (V : Finset Space) : MeasurableSet (hull V) :=
  (V.finite_toSet.isClosed_convexHull ℝ).measurableSet

theorem fan_sum (hy : UnitSet Y) (hb : Base Y T o) (ho : o ∈ hull V) :
    (∑ k ∈ keys Y, volume.real (clipped Y V T o k)) = volume.real (germ o (hull V)) := by
  have hm := (stable_convex ho (convex_convexHull ..)).measurable (hull_meas V)
  have he : (⋃ k ∈ keys Y, clipped Y V T o k) =ᵐ[volume] germ o (hull V) := by
    filter_upwards [hb.full hy] with x hx
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨k,hk,hh⟩
      rw [clipped_eq hy hb ho ((mem_keys hy).mp hk)] at hh
      exact hh.2
    intro h
    obtain ⟨k,hk,hh⟩ := Set.mem_iUnion₂.mp (hx.mpr (mem_closedBall.mpr (by
      rw [dist_zero_right];exact h.1)))
    exact ⟨k,hk,by rw [clipped_eq hy hb ho ((mem_keys hy).mp hk)];exact ⟨hh,h⟩⟩
  rw [← measureReal_congr he]
  symm
  apply measureReal_biUnion_finset₀
  · intro i hi j hj hn
    have h₁ := (mem_keys hy).mp hi
    have h₂ := (mem_keys hy).mp hj
    change AEDisjoint volume (clipped Y V T o i) (clipped Y V T o j)
    rw [clipped_eq hy hb ho h₁,clipped_eq hy hb ho h₂]
    exact (hb.disjoint hy h₁ h₂ hn).mono Set.inter_subset_left Set.inter_subset_left
  · intro i hi
    have h₁ := (mem_keys hy).mp hi
    rw [clipped_eq hy hb ho h₁]
    exact ((hb.measurable hy h₁).inter hm).nullMeasurableSet
  intro i hi
  rw [clipped_eq hy hb ho ((mem_keys hy).mp hi)]
  exact measure_ne_top_of_subset Set.inter_subset_left (fan_finite Y T o i)

theorem Model.fan_sum (D : Model V) (hy : UnitSet Y) (hs : V ⊆ Y) (hw : Walled Y V)
    (hb : Base Y T o) (ho : o ∈ hull V) :
    (∑ k ∈ chamberKeys Y V, volume.real (clipped Y V T o k)) =
      volume.real (germ o (hull V)) := by
  rw [← Chamber.fan_sum hy hb ho]
  apply sum_subset (filter_subset ..)
  intro k hk hn
  have h := (mem_keys hy).mp hk
  by_cases he : T ⊆ k.1
  · have hg : Stable o (body Y k ∩ hull V) :=
      fun y hy' t ht hu => ⟨hb.stable hy h he y hy'.1 t ht hu,
        stable_convex ho (convex_convexHull ..) y hy'.2 t ht hu⟩
    have hz : ∀ᵐ x ∂volume, x ∉ germ o (body Y k ∩ hull V) := by
      filter_upwards [step_ae o (D.labels hy hs hw h)] with x hx hm
      obtain ⟨i,hi⟩ := (hg.eventually hm).exists
      exact hn (mem_filter.mpr ⟨hk,hx i hi.1 hi.2⟩)
    rw [ae_iff] at hz
    simp only [not_not,Set.ofPred_mem_eq] at hz
    simp [clipped,he,measureReal_def,hz]
  simp [clipped,he]

def solid (Q : Set Space) (p : Space) := 3 * volume.real (germ p Q)
def dihedral (Q : Set Space) (p q : Space) := 3/2 * volume.real (germ (avg {p,q}) Q)
def corner (Y V : Finset Space) (k : Key) (p : Space) := 3*volume.real (clipped Y V {p} p k)
def side (Y V : Finset Space) (k : Key) (p q : Space) :=
  3/2 * volume.real (clipped Y V {p,q} (avg {p,q}) k)

theorem Model.solid_sum (D : Model V) (hy : UnitSet Y) (hs : V ⊆ Y) (hw : Walled Y V)
    (hp : p ∈ V) :
    ∑ k ∈ chamberKeys Y V, corner Y V k p = solid (hull V) p := by
  unfold corner solid
  rw [← mul_sum,D.fan_sum hy hs hw (vertex_base hy (hs hp)) (subset_convexHull ℝ _ hp)]

theorem Model.dihedral_sum (D : Model V) (hy : UnitSet Y) (hs : V ⊆ Y) (hw : Walled Y V)
    (hp : p ∈ V) (hq : q ∈ D.edges p) :
    ∑ k ∈ chamberKeys Y V, side Y V k p q = dihedral (hull V) p q := by
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  obtain ⟨hn,hq⟩ := mem_erase.mp hq
  have hd : ‖p-q‖ < 2*R := by
    have h₁ := dist_triangle4 p (D.partner p) (D.partner q) q
    rw [he,dist_comm (D.partner q) q] at h₁
    rw [← dist_eq_norm]
    linarith [D.close _ hp,D.close _ hq,Link.Flux.rRange.1]
  have hb := pair_base hy (hs hp) (hs hq) hn.symm hd
  have ho : avg {p,q} ∈ hull V :=
    convexHull_mono (coe_subset.mpr (insert_subset hp (singleton_subset_iff.mpr hq))) hb.convex
  unfold side dihedral
  rw [← mul_sum,D.fan_sum hy hs hw hb ho]

end Liu.Fold.Chamber
end
end

/-! ## WallTetra — A weight gap at the barycenter forces four labels and constructs a four-site power cell -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


theorem own_radius (Y : Finset Space) (hp : p ∈ Y) (x : Space) : radiusSq Y x p = 0 := by
  have he : Power.Empty Y {p} p 0 :=
    ⟨singleton_subset_iff.mpr hp,singleton_nonempty _,sq_nonneg _,by simp,fun _ _ => sq_nonneg _⟩
  exact he.radius x

theorem missing_gap {a : Space → ℝ} (hy : UnitSet Y) (hp : p ∈ Y) (ha : Weights Y x z a)
    (hn : p ∉ supp Y a) : 1 ≤ Power.cost Y x p - Power.cost Y x z := by
  have hh : ∑ q ∈ Y, a q ≤ ∑ q ∈ Y, a q * ‖q-p‖^2 := by
    apply sum_le_sum
    intro q hq
    by_cases he : q = p
    · subst q
      have h₀ : a p = 0 := (ha.pos _ hp).antisymm' (le_of_not_gt fun h =>
        hn (mem_filter.mpr ⟨hp,h⟩))
      simp [h₀]
    exact le_mul_of_one_le_right (ha.pos _ hq) (hy hq hp he)
  rw [ha.gap,own_radius Y hp]
  simp only [sub_zero]
  by_cases h : ∑ q ∈ Y, a q = 1
  · rw [h,sub_self,zero_mul,add_zero]
    exact h.symm.trans_le hh
  have h' := empty_ball x z hp
  rw [ha.boundary h] at h'
  have hm : 1 ≤ R^2 + ‖p-z‖^2 := by linarith [R_sq]
  linarith only [hh,le_mul_of_one_le_right (sub_nonneg.mpr ha.mass) hm]

theorem mean_gap (hs : V ⊆ Y) (hp : p ∈ V) (z : Space) :
    (V.card:ℝ)*(Power.cost Y (avg V) p - Power.cost Y (avg V) z) ≤
    ∑ q ∈ V, ‖q-p‖^2 := by
  have h₀ : 0 < (V.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hp⟩)
  have hsum : ∑ q ∈ V, (q-z) = (V.card:ℝ) • (avg V-z) := by
    rw [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,avg,smul_inv_smul₀ h₀.ne']
  have h : ∑ q ∈ V, (radiusSq Y (avg V) z - 2*⟪q-z,p-z⟫ + ‖p-z‖^2) ≤
      ∑ q ∈ V, ‖q-p‖^2 := by
    refine sum_le_sum fun q hq => ?_
    rw [squared q z p]
    linarith only [empty_ball (avg V) z (hs hq)]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← mul_sum,← sum_inner,hsum,real_inner_smul_left] at h
  have ht := own_radius Y (hs hp) (avg V)
  unfold radiusSq at ht h
  rw [squared (avg V) z p] at ht
  linarith only [h,congrArg (fun t => (V.card:ℝ)*t) ht]

def DenseFour (V : Finset Space) :=
  V.card = 4 ∧ ∀ p ∈ V, (∑ q ∈ V, ‖q-p‖^2) < (V.card:ℝ)

theorem dense_four (hc : V.card = 4) (hd : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → ‖p-q‖ ≤ 1.002) :
    DenseFour V := by
  refine ⟨hc,fun p hp => ?_⟩
  have h : (∑ q ∈ V.erase p, ‖q-p‖^2) ≤ ∑ _q ∈ V.erase p, (1.002:ℝ)^2 :=
    sum_le_sum fun q hq => pow_le_pow_left₀ (norm_nonneg _) (hd q (mem_erase.mp hq).2 p hp
      (mem_erase.mp hq).1) _
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hp,hc] at h
  rw [← sum_erase_add _ (fun q => ‖q-p‖^2) hp,sub_self,norm_zero,hc]
  norm_num at h ⊢;linarith

theorem DenseFour.cell (h : DenseFour V) (hy : UnitSet Y) (hs : V ⊆ Y) :
    ∃ z, Cell Y V z := by
  obtain ⟨z,a,ha⟩ := exists_least hy (avg V)
  have hsub : V ⊆ supp Y a := by
    intro p hp
    by_contra hn
    have hh := mul_le_mul_of_nonneg_left (missing_gap hy (hs hp) ha.1 hn) (Nat.cast_nonneg V.card)
    exact (h.2 p hp).not_ge (by simpa using hh.trans (mean_gap hs hp z))
  have he := eq_of_subset_of_card_le hsub ((ha.limit_four hy).trans_eq h.1.symm)
  have hc : (supp Y a).card = 4 := he ▸ h.1
  refine ⟨z,Or.inr ⟨h.1,_,(ha.four hy hc).1,?_⟩⟩
  nth_rw 1 [he]
  exact ha.1.empty (card_pos.mp (by omega))

theorem DenseFour.key (h : DenseFour V) (hy : UnitSet Y) (hs : V ⊆ Y) :
    ∃ k ∈ keys Y, k.1 = V ∧ body Y k = hull V := by
  obtain ⟨z,hz⟩ := h.cell hy hs
  exact ⟨(V,some z),(mem_keys hy).mpr hz,rfl,by simp [body,shape,h.1,hull]⟩

end Liu.Fold.Chamber
end
end

/-! ## WallFamily — The chamber system of nearly regular tetrahedra without additional labeling or tiling data -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


def tetrahedra (Y : Finset Space) := Y.powerset.filter fun V =>
  V.card = 4 ∧ ∀ p ∈ V, ∀ q ∈ V, p ≠ q → ‖p-q‖ ≤ 1.002

abbrev Tet (Y : Finset Space) := ↥(tetrahedra Y)

namespace Tet
variable (D : Tet Y) (hy : UnitSet Y)
theorem sub : D.val ⊆ Y := mem_powerset.mp (mem_filter.mp D.property).1
theorem size : D.val.card = 4 := (mem_filter.mp D.property).2.1
theorem close : ∀ p ∈ D.val, ∀ q ∈ D.val, p ≠ q → ‖p-q‖ ≤ 1.002 :=
  (mem_filter.mp D.property).2.2
theorem dense : DenseFour D.val := dense_four D.size D.close
theorem near (hp : p ∈ D.val) : dist p (avg D.val) ≤ 1.002 := by
  have hh : p - avg D.val = (D.val.card:ℝ)⁻¹ • ∑ q ∈ D.val, (p-q) := by
    rw [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,avg,
      inv_smul_smul₀ (by rw [D.size];norm_num)]
  rw [dist_eq_norm,hh,norm_smul,Real.norm_of_nonneg (by positivity)]
  have h : ‖∑ q ∈ D.val, (p-q)‖ ≤ ∑ _q ∈ D.val, (1.002:ℝ) := by
    refine (norm_sum_le ..).trans (sum_le_sum fun q hq => ?_)
    by_cases he : p = q
    · rw [he,sub_self,norm_zero];norm_num
    exact D.close _ hp _ hq he
  rw [sum_const,nsmul_eq_mul,D.size] at h
  rw [D.size];norm_num at h ⊢;linarith

theorem raw : ¬ (critical D.val).Nonempty := by
  rintro ⟨E,hE⟩
  obtain ⟨he,h₂,hc⟩ := mem_critical.mp hE
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h₂
  rw [length_pair hxy,Bump.critical,Bump.hi] at hc
  linarith [D.close x (he (mem_insert_self ..)) y (he (by simp)) hxy,Marchal.bounds.1]

include hy in
theorem exists_idx : ∃ i : Fin (keys Y).card, (idx Y i).1 = D.val ∧
    body Y (idx Y i) = hull D.val := by
  obtain ⟨k,hk,h₁,h₂⟩ := D.dense.key hy D.sub
  obtain ⟨i,rfl⟩ := ((mem_keys hy).mp hk).index hy
  exact ⟨i,h₁,h₂⟩

def index (hy : UnitSet Y) (D : Tet Y) := (D.exists_idx hy).choose
theorem label : (idx Y (D.index hy)).1 = D.val := (D.exists_idx hy).choose_spec.1
theorem exact_body : body Y (idx Y (D.index hy)) = hull D.val := (D.exists_idx hy).choose_spec.2

theorem index_inj (hy : UnitSet Y) : Function.Injective (index hy) := by
  intro i j he
  exact Subtype.ext ((i.label hy).symm.trans ((congrArg (fun c => (idx Y c).1) he).trans (j.label hy)))

include hy in
theorem covered_hull : hull D.val ⊆ covered Y := by
  rw [← D.exact_body hy]
  exact (idx_valid hy _).subset

def piece (hy : UnitSet Y) (D : Tet Y) : Piece (mesh Y hy) where
  cells := {D.index hy}
  Q := hull D.val
  bQ := avg D.val
  measurable := hull_meas _
  short := convexHull_min (fun _ hp => mem_closedBall.mpr (by linarith [D.near hp]))
    (convex_closedBall ..)
  raw i hi := by
    rw [mem_singleton.mp hi]
    change ¬ (critical (idx Y (D.index hy)).1).Nonempty
    rw [D.label hy];exact D.raw
  tile := by
    rw [Set.inter_eq_self_of_subset_left (D.covered_hull hy)]
    have h : (mesh Y hy).bulk.body (D.index hy) = hull D.val := D.exact_body hy
    simp [h]
  patches i hi := by
    rw [mem_singleton.mp hi]
    change skin (idx Y (D.index hy)).1 ⊆ _
    rw [area_zero (k := idx Y (D.index hy)) (by rw [D.label hy,D.size];norm_num)]
    exact Set.empty_subset _
  marks i hi := by
    rw [mem_singleton.mp hi]
    obtain ⟨p,hp⟩ := (idx_valid hy (D.index hy)).data.2.1
    have ht := (idx_valid hy (D.index hy)).near hp
    have hp' : p ∈ D.val := D.label hy ▸ hp
    change mark (idx Y (D.index hy)) ∈ closedBall _ _
    apply mem_closedBall.mpr
    rw [dist_comm] at ht
    linarith [dist_triangle (mark (idx Y (D.index hy))) p (avg D.val),D.near hp',Link.Flux.rRange.2]

def system (hy : UnitSet Y) : System (mesh Y hy) (univ : Finset (Tet Y)) where
  part := piece hy
  separate := by
    intro i _ j _ hn
    change Disjoint ({i.index hy} : Finset _) {j.index hy}
    exact disjoint_singleton.mpr (fun h => hn (index_inj hy h))
  empty_space := by
    intro i _ j _ _
    have h : (i.piece hy).gap = ∅ := Set.sdiff_eq_empty.mpr (i.covered_hull hy)
    change AEDisjoint volume (i.piece hy).gap (j.piece hy).gap
    rw [h];exact Disjoint.aedisjoint (by simp)

end Tet
end Liu.Fold.Chamber
end
end

/-! ## WallBalance — Geometric mass, nonnegativity and simultaneous balance for tetrahedral chambers -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


def actualCoef (V : Finset Space) (p : Space) :=
  (1+12*b)/(4*π) * solid (hull V) p - b/(2*π) *
    ∑ q ∈ V.erase p, dihedral (hull V) p q * value p q

def actualMass (V : Finset Space) :=
  rho*volume.real (hull V) - ∑ p ∈ V, actualCoef V p

namespace Tet
variable (D : Tet Y) (hy : UnitSet Y)

theorem coeff (hp : p ∈ D.val) :
    (D.piece hy).alpha p = actualCoef D.val p := by
  have h : (D.piece hy).alpha p = co Y (idx Y (D.index hy)) p := by
    change (∑ i ∈ ({D.index hy} : Finset _), (mesh Y hy).coef i p) = _
    rw [sum_singleton];rfl
  rw [h,co_local Y _ (idx_valid hy _) p,D.label hy,actualCoef,omega,fan,
    D.label hy,ite_eq_left (singleton_subset_iff.mpr hp),D.exact_body hy,solid]
  congr 2
  apply sum_congr rfl
  intro q hq
  have h' : ({p,q} : Finset Space) ⊆ (idx Y (D.index hy)).1 := by
    rw [D.label hy]
    exact insert_subset hp (singleton_subset_iff.mpr (mem_erase.mp hq).2)
  rw [theta,fan,ite_eq_left h',D.exact_body hy,dihedral]

theorem mass : (D.piece hy).mass = actualMass D.val := by
  have he : ∀ p ∈ Y, p ∉ D.val → (D.piece hy).alpha p = 0 := by
    intro p _ hn
    change (∑ i ∈ ({D.index hy} : Finset _), (mesh Y hy).coef i p) = _
    rw [sum_singleton]
    exact co_zero (k := idx Y (D.index hy)) Y (by rwa [D.label hy])
  rw [Piece.mass,← sum_subset D.sub he,sum_congr rfl (fun p hp => D.coeff hy hp)]
  rfl

theorem mass_nn (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus) (hy : UnitSet Y) :
    0 ≤ actualMass D.val := by
  rw [← D.mass hy]
  exact Piece.mass_nonnegative _ (Link.mesh_laws hw hs hy)

def term (V : Finset Space) (F : Set Space) :=
  (∑ p ∈ V, actualCoef V p * atom p F) - rho*volume.real (F ∩ hull V) +
    actualMass V * atom (avg V) F

theorem geometric {F : Set Space} (hf : MeasurableSet F) : (D.piece hy).term F = term D.val F := by
  have he : ∀ p ∈ Y, p ∉ D.val → (D.piece hy).alpha p * atom p F = 0 := by
    intro p _ hn
    change (∑ i ∈ ({D.index hy} : Finset _), (mesh Y hy).coef i p) * _ = _
    rw [sum_singleton]
    exact mul_eq_zero_of_left (co_zero (k := idx Y (D.index hy)) Y (by rwa [D.label hy])) _
  rw [Piece.term_eval _ hf,D.mass hy,← sum_subset D.sub he,
    sum_congr rfl (fun p hp => congrArg (· * atom p F) (D.coeff hy hp))]
  rfl

theorem balance (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hy : UnitSet Y) {F : Set Space} (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    Oler.Local.count Y F - rho*volume.real F +
      ((system hy).adjusted (Link.mesh_laws hw hs hy)).real F =
      (∑ i : Tet Y, term i.val F) +
      (∑ c ∈ univ \ (system hy).cells, (mesh Y hy).nuCell c F) +
      ∑ E ∈ (mesh Y hy).edges, (mesh Y hy).nuEdge E F := by
  refine Eq.trans ((system hy).balance (Link.mesh_laws hw hs hy) hf hb) ?_
  have h : (∑ i : Tet Y, ((system hy).part i).term F) =
      ∑ i : Tet Y, term i.val F := sum_congr rfl fun i _ => i.geometric hy hf
  rw [h]

end Tet
end Liu.Fold.Chamber
end
end

/-! ## WallClipped — Geometric mass after clipping closed model chambers including octahedra -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


def sectorCoef (Y V : Finset Space) (k : Key) (p : Space) :=
  (1+12*b)/(4*π) * corner Y V k p - b/(2*π) *
    ∑ q ∈ V.erase p, side Y V k p q * value p q

def sectorMass (Y V : Finset Space) (k : Key) :=
  rho*volume.real (body Y k ∩ hull V) - ∑ p ∈ V, sectorCoef Y V k p

theorem hull_finite (V : Finset Space) : volume (hull V) ≠ ⊤ :=
  (V.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne

namespace Model
variable (D : Model V) (hy : UnitSet Y) (hs : V ⊆ Y) (hw : Walled Y V)
include D hy hs hw

theorem coeff_sum (hp : p ∈ V) :
    ∑ k ∈ chamberKeys Y V, sectorCoef Y V k p = actualCoef V p := by
  unfold sectorCoef actualCoef
  rw [sum_sub_distrib,← mul_sum,D.solid_sum hy hs hw hp,← mul_sum,sum_comm]
  congr 2
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_mul]
  by_cases he : q ∈ D.edges p
  · rw [D.dihedral_sum hy hs hw hp he]
  rw [D.diagonal hp (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm he,mul_zero,mul_zero]

theorem volume_sum :
    ∑ k ∈ chamberKeys Y V, volume.real (body Y k ∩ hull V) =
      volume.real (hull V ∩ covered Y) := by
  rw [← measureReal_congr (D.tile hy hs hw)]
  symm
  apply measureReal_biUnion_finset₀
  · intro i hi j hj hn
    exact (((mem_keys hy).mp (mem_filter.mp hi).1).disjoint
      ((mem_keys hy).mp (mem_filter.mp hj).1) hy hn).mono
        Set.inter_subset_left Set.inter_subset_left
  · exact fun k _ => ((body_measurable hy k).inter (hull_meas _)).nullMeasurableSet
  exact fun _ _ => measure_ne_top_of_subset Set.inter_subset_right (hull_finite V)

theorem geometric_mass :
    actualMass V = rho*volume.real (hull V \ covered Y) +
      ∑ k ∈ chamberKeys Y V, sectorMass Y V k := by
  have hh : volume.real (hull V \ covered Y) =
      volume.real (hull V) - volume.real (hull V ∩ covered Y) := by
    have h := measureReal_sdiff (μ := volume) (show hull V ∩ covered Y ⊆ hull V from
      Set.inter_subset_left) ((hull_meas V).inter (covered_compact Y).measurableSet) (hull_finite V)
    simpa using h
  unfold actualMass sectorMass
  rw [sum_sub_distrib,← mul_sum,D.volume_sum hy hs hw,hh,sum_comm (s := chamberKeys Y V),
    sum_congr rfl (fun p hp => D.coeff_sum hy hs hw hp)]
  ring

end Model
end Liu.Fold.Chamber
end
end

/-! ## WallUncut — Three-site and four-site cells are selected or excluded as a whole -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o u v w x y z : Space} {r : ℝ} {k : Key} {Q U : Set Space}


theorem convex_key (hk : Valid Y k) (hn : 3 ≤ k.1.card) : Convex ℝ (body Y k) := by
  obtain ⟨s,_|z⟩ := k
  · exact False.elim ((show 3 ≤ s.card from hn).not_gt
      (Nat.lt_succ_of_le (show s.card ≤ 2 from hk.2.2.1)))
  exact convex_convexHull ..

theorem uncut (hy : UnitSet Y) (hw : Walled Y V) (hk : Valid Y k) (hn : 3 ≤ k.1.card) :
    (body Y k ∩ hull V =ᵐ[volume] body Y k) ∨ (body Y k ∩ hull V =ᵐ[volume] ∅) := by
  have hh : interior (body Y k) ⊆ interior (hull V) ∪ (hull V)ᶜ := by
    intro x hx
    by_cases h : x ∈ hull V
    · left;by_contra hi
      obtain ⟨S,hs,hm⟩ := hw _ ⟨subset_closure h,hi⟩
      exact Set.disjoint_left.mp (hs.avoids hy hk) hm hx
    exact Or.inr h
  have h := convex_key hk hn
  have ha : ∀ᵐ x ∂volume, x ∈ body Y k → x ∈ interior (body Y k) := by
    have hf : ∀ᵐ x ∂volume, x ∉ frontier (body Y k) := by
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using h.addHaar_frontier volume
    filter_upwards [hf] with x hx hx' using by_contra fun ht => hx ⟨subset_closure hx',ht⟩
  rcases h.interior.isPreconnected.subset_or_subset isOpen_interior
    (show IsClosed (hull V) from V.finite_toSet.isClosed_convexHull ℝ).isOpen_compl
    (Set.disjoint_left.mpr fun _ h h' => h' (interior_subset h)) hh with hi|hi
  · left;filter_upwards [ha] with x hx
    exact ⟨fun h => h.1,fun h => ⟨h,interior_subset (hi (hx h))⟩⟩
  right;filter_upwards [ha] with x hx
  exact iff_of_false (fun h => hi (hx h.1) h.2) (Set.notMem_empty _)

theorem stable_germ_ae (hQ : Stable o Q) (hU : Stable o U) (he : Q =ᵐ[volume] U) :
    germ o Q =ᵐ[volume] germ o U := by
  filter_upwards [step_ae o he] with x h
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := (hQ.eventually hx).exists
    exact ⟨hx.1,_,step_pos n,(h n).mp hn⟩
  intro hx
  obtain ⟨n,hn⟩ := (hU.eventually hx).exists
  exact ⟨hx.1,_,step_pos n,(h n).mpr hn⟩

theorem clip_ae (hy : UnitSet Y) (hk : Valid Y k) (hs : k.1 ⊆ V)
    (ho : o ∈ convexHull ℝ (T : Set Space))
    (he : body Y k ∩ hull V =ᵐ[volume] U) (hst : T ⊆ k.1 → Stable o U) :
    clipped Y V T o k =ᵐ[volume] (if T ⊆ k.1 then germ o U else ∅) := by
  unfold clipped
  split_ifs with h
  · have h' := convexHull_mono (coe_subset.mpr h) ho
    have h'' := convexHull_mono (coe_subset.mpr hs) h'
    exact stable_germ_ae (fun y hy' t ht hu => ⟨hk.stable hy h' y hy'.1 t ht hu,
      stable_convex h'' (convex_convexHull ..) y hy'.2 t ht hu⟩) (hst h) he
  exact Eventually.of_forall fun _ => Iff.rfl

theorem center_in (p q : Space) : avg {p,q} ∈ convexHull ℝ ((↑({p,q} : Finset Space)) : Set Space) := by
  by_cases hn : p = q
  · subst q;simp [avg]
  rw [avg_pair hn,smul_add]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (by norm_num) (by norm_num) (by norm_num)

theorem whole_coef (hy : UnitSet Y) (hk : Valid Y k) (hs : k.1 ⊆ V) (hv : V ⊆ Y)
    (he : body Y k ∩ hull V =ᵐ[volume] body Y k) (p : Space) :
    sectorCoef Y V k p = co Y k p := by
  have h : ∀ {T : Finset Space} {o : Space}, o ∈ convexHull ℝ (T : Set Space) →
      volume.real (clipped Y V T o k) = volume.real (fan Y T o k) :=
    fun ho => measureReal_congr (clip_ae hy hk hs ho he fun hh =>
      hk.stable hy (convexHull_mono (coe_subset.mpr hh) ho))
  rw [sectorCoef,co,corner,h (by simp : p ∈ convexHull ℝ (↑({p} : Finset Space) : Set Space)),omega]
  congr 2
  simp only [side,h (center_in _ _),theta]
  apply sum_subset (erase_subset_erase p hv)
  intro q hq hn
  have hn' : q ∉ k.1 := fun hh => hn (mem_erase.mpr ⟨(mem_erase.mp hq).1,hs hh⟩)
  have hz := theta_zero Y hn' p
  rw [theta_symm] at hz
  exact mul_eq_zero_of_left hz _

theorem void_coef (hy : UnitSet Y) (hk : Valid Y k) (hs : k.1 ⊆ V)
    (he : body Y k ∩ hull V =ᵐ[volume] ∅) (p : Space) : sectorCoef Y V k p = 0 := by
  have h : ∀ {T : Finset Space} {o : Space}, o ∈ convexHull ℝ (T : Set Space) →
      volume.real (clipped Y V T o k) = 0 := by
    intro T o ho
    rw [measureReal_congr (clip_ae hy hk hs ho he (by simp [Stable]))]
    have hi : germ o ∅ = ∅ := by ext;simp [germ]
    simp [hi]
  simp [sectorCoef,corner,side,h (by simp : p ∈ convexHull ℝ (↑({p} : Finset Space) : Set Space)),
    h (center_in _ _)]

theorem Model.large_nn (D : Model V) (hy : UnitSet Y) (hs : V ⊆ Y) (hw : Walled Y V)
    (hl : (mesh Y hy).Laws) (hk : k ∈ chamberKeys Y V) (hn : 3 ≤ k.1.card) :
    0 ≤ sectorMass Y V k := by
  obtain ⟨hk,hv⟩ := mem_filter.mp hk
  have h := (mem_keys hy).mp hk
  rcases uncut hy hw h hn with he|he
  · have hsum : ∑ p ∈ V, sectorCoef Y V k p = ∑ p ∈ Y, co Y k p := by
      rw [sum_congr rfl fun p _ => whole_coef hy h hv hs he p]
      exact sum_subset hs fun p _ hp => co_zero Y (fun h => hp (hv h))
    obtain ⟨i,rfl⟩ := h.index hy
    have hh := hl.cells i
    have hc : ¬ ((mesh Y hy).crit i).Nonempty := D.no_critical _ hv
    rw [ite_eq_right hc] at hh
    rw [sectorMass,measureReal_congr he,hsum]
    exact (mul_nonneg (by linarith [tau_lower] : 0 ≤ tau)
      ((mesh Y hy).exposed.nonneg i MeasurableSet.univ)).trans hh
  simp [sectorMass,measureReal_congr he,void_coef hy h hv he]

end Liu.Fold.Chamber
end
end
