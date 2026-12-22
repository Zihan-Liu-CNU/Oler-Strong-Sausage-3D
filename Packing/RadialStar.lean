module

public import Packing.RadialGrid
public import Oler.PowerPayment
public import Packing.BlockPlan

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## RadialFans — Recovering power cell angles and vertex coefficients by filtering chambers by label -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber

def incident (Y : Finset Space) (k : Key) := (modelRooms Y).filter fun V => k.1 ⊆ V

theorem Tiled.cuts (h : Tiled Y z I) (hy : UnitSet Y) (hk : Valid Y k)
    (hd : dist (Power.mark k) z ≤ 40) : Cuts (incident Y k) (body Y k) := by
  refine ⟨fun _ hv _ ht => room_disjoint hy (mem_filter.mp hv).1 (mem_filter.mp ht).1,?_⟩
  filter_upwards [generic_ae Y,trace hy hk] with x hx ht hb
  obtain ⟨V,hv,hm⟩ := h.full x (mem_closedBall.mpr (by
    linarith [hk.bulk_bound hb,Link.Flux.rRange.2,dist_triangle x (Power.mark k) z]))
  obtain ⟨hs,⟨D⟩,hw,_⟩ := room_data (h.listed hv)
  refine ⟨V,mem_filter.mpr ⟨h.listed hv,?_⟩,hm⟩
  exact fun _ hp => D.no_extra hy hs (hk.data.1 hp)
    (hw.bound hm hx.free (ht hb (subset_convexHull ℝ _ hp)))

theorem Cuts.fan (h : Cuts (incident Y k) (body Y k)) (hy : UnitSet Y) (hk : Valid Y k)
    (ho : o ∈ poly T) :
    (∑ V ∈ incident Y k, volume.real (Chamber.clipped Y V T o k)) = volume.real (Power.fan Y T o k) := by
  by_cases he : T ⊆ k.1
  · simp only [Chamber.clipped,Power.fan,ite_eq_left he]
    have ht : o ∈ poly k.1 := convexHull_mono (coe_subset.mpr he) ho
    exact h.cones (body_measurable hy _) (hk.stable hy ht)
      (fun _ hv => convexHull_mono (coe_subset.mpr (mem_filter.mp hv).2) ht)
  simp [Chamber.clipped,Power.fan,he]

theorem local_sector (hs : k.1 ⊆ V) (p : Space) :
    sectorCoef Y V k p = (1+12*Oler.b)/(4*π) * Chamber.corner Y V k p - Oler.b/(2*π) *
      ∑ q ∈ k.1.erase p, Chamber.side Y V k p q * value p q := by
  unfold sectorCoef
  congr 2
  symm
  apply sum_subset (erase_subset_erase _ hs)
  intro q hq hn
  have he : ¬ ({p,q} : Finset Space) ⊆ k.1 :=
    fun hh => hn (mem_erase.mpr ⟨(mem_erase.mp hq).1,hh (by simp)⟩)
  simp [Chamber.side,Chamber.clipped,he]

theorem Cuts.coef (h : Cuts (incident Y k) (body Y k)) (hy : UnitSet Y) (hk : Valid Y k)
    (p : Space) :
    (∑ V ∈ incident Y k, sectorCoef Y V k p) = co Y k p := by
  rw [co_local Y k hk,sum_congr (rfl : incident Y k = _) (fun V hv => local_sector (V := V) (Y := Y) (k := k)
    (mem_filter.mp hv).2 p),sum_sub_distrib,← mul_sum,← mul_sum,sum_comm]
  have hp : p ∈ poly {p} := subset_convexHull ℝ _ (mem_singleton_self p)
  simp only [Chamber.corner,← mul_sum,h.fan hy hk hp,omega]
  congr 2
  refine sum_congr rfl fun q _ => ?_
  simp only [← sum_mul,Chamber.side,← mul_sum,h.fan hy hk (center_in p q),theta]

end Liu.Fold.Align

/-! ## RadialSurface — Reassembling spherical patches from exposed directions away from walls -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split Oler.Rays

namespace Tiled
variable (h : Tiled Y z I) (hy : UnitSet Y)
include h hy

theorem sky_sum (hk : Valid Y k) (hd : dist (Power.mark k) z ≤ 40) (hf : MeasurableSet F) :
    (∑ V ∈ modelRooms Y, (surface Y).real ((F ∩ interior (hull V)) ∩ skin k.1)) =
      (surface Y).real (F ∩ skin k.1) := by
  let := covered_finite Y
  let H := ⋃ V ∈ modelRooms Y, interior (hull V)
  have hm : MeasurableSet H := (isOpen_biUnion fun _ _ => isOpen_interior).measurableSet
  have he : (surface Y).real ((F ∩ H) ∩ skin k.1) = (surface Y).real (F ∩ skin k.1) := by
    by_cases ha : ∃ p, k.1 = {p}
    · obtain ⟨p,hp⟩ := ha
      have hy' := hk.data.1 (show p ∈ k.1 by simp [hp])
      have ht : (F ∩ H) ∩ clear Y p = F ∩ clear Y p := by
        ext x
        refine ⟨fun h => ⟨h.1.1,h.2⟩,fun hh => ⟨⟨hh.1,?_⟩,hh.2⟩⟩
        have hs : x ∈ skin k.1 := by rw [hp,skin_single];exact hh.2.1
        obtain ⟨V,hv,hx⟩ := h.full x (mem_closedBall.mpr (by
          linarith [hk.skin_bound hs,Link.Flux.rRange.2,dist_triangle x (Power.mark k) z]))
        exact Set.mem_iUnion₂.mpr ⟨V,h.listed hv,free_interior (h.listed hv) hx (clear_free hy hh.2)⟩
      rw [hp,patch_single hy' (hf.inter hm),patch_single hy' hf,ht]
    simp [skin_empty (not_exists.mp ha)]
  rw [← he,← measureReal_biUnion_finset₀ _ _ (fun _ _ => measure_ne_top _ _)]
  · apply congrArg
    ext x
    simp only [H,Set.mem_iUnion₂,Set.mem_inter_iff]
    aesop
  · exact fun _ hv _ ht hn => ((interiors hy hv ht hn).mono
      (fun _ h => h.1.2) (fun _ h => h.1.2)).aedisjoint
  exact fun _ _ => ((hf.inter isOpen_interior.measurableSet).inter
    (skin_measurable _)).nullMeasurableSet

theorem patch_sum (i : Fin (keys Y).card) (hd : dist ((mesh Y hy).mark i) z ≤ 40)
    (hf : MeasurableSet F) :
    (∑ V ∈ modelRooms Y, patchPart Y V (idx Y i) F) = (mesh Y hy).exposed.part i F := by
  simp only [patchPart,Pieces.part,part_apply hf,← Set.inter_assoc]
  exact h.sky_sum hy (idx_valid hy i) hd hf

end Tiled

end Liu.Fold.Align

/-! ## RadialCore — Recovering each cell from the volumes and atoms of its pieces -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split

theorem atom_slice (hs : k.1 ⊆ V) (F : Set Space) :
    (∑ p ∈ V, sectorCoef Y V k p * atom p F) =
      ∑ p ∈ k.1, sectorCoef Y V k p * atom p F := by
  symm
  exact sum_subset hs (fun p _ hn => by rw [off_vertex Y V _ hn,zero_mul])

theorem Cuts.cell (h : Cuts (incident Y k) (body Y k)) (hy : UnitSet Y) (hk : Valid Y k)
    (hf : MeasurableSet F) :
    (∑ V ∈ incident Y k, core Y V k F) =
      (∑ p ∈ Y, co Y k p * atom p F) - rho*volume.real (F ∩ body Y k) := by
  simp only [core_eval Y _ k hf,sum_sub_distrib,← mul_sum]
  rw [show (∑ V ∈ incident Y k, volume.real (F ∩ (body Y k ∩ hull V))) =
    volume.real (F ∩ body Y k) from h.volume_sum (body_measurable hy k) hf]
  congr 1
  rw [sum_congr (rfl : incident Y k = _) (fun V hv =>
    atom_slice (Y := Y) (V := V) (k := k) (mem_filter.mp hv).2 F),sum_comm]
  rw [← sum_subset hk.data.1 (f := fun p => co Y k p * atom p F)
    (fun p _ hn => by rw [co_zero Y hn,zero_mul])]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_mul,h.coef hy hk]

theorem Tiled.original_cell (h : Tiled Y z I) (hy : UnitSet Y) (i : Fin (keys Y).card)
    (hd : dist ((mesh Y hy).mark i) z ≤ 40) (hf : MeasurableSet F) :
    (∑ V ∈ modelRooms Y, if (idx Y i).1 ⊆ V then core Y V (idx Y i) F else 0) =
      (mesh Y hy).P i F := by
  rw [← sum_filter,Mesh.P_eval,Pieces.part,part_apply hf]
  exact (h.cuts hy (idx_valid hy i) hd).cell hy (idx_valid hy i) hf

theorem Tiled.rest_atom (h : Tiled Y z I) (hy : UnitSet Y) (i : Fin (keys Y).card)
    (hd : dist ((mesh Y hy).mark i) z ≤ 40) :
    ∃ c : ℝ, ∀ F, MeasurableSet F →
      residual hy (modelRooms Y) i F = c * atom ((mesh Y hy).mark i) F := by
  have hn : ¬ ((mesh Y hy).crit i).Nonempty := h.no_cell hy (idx_valid hy i) hd
  let m := mesh Y hy
  refine ⟨m.gamma i - tau*m.area i -
    ∑ V ∈ modelRooms Y, fraction Y V (idx Y i) * m.bonus i Set.univ,?_⟩
  intro F hf
  have hc (V) : (if (idx Y i).1 ⊆ V then core Y V (idx Y i) else (0 : SM)) F =
      if (idx Y i).1 ⊆ V then core Y V (idx Y i) F else 0 := by split <;> rfl
  simp only [Split.residual,sub_apply,Mesh.cell_eval,ite_eq_right hn,sums,fragment,add_apply,
    smul_apply,smul_eq_mul,hc,sum_add_distrib,← mul_sum,← sum_mul]
  rw [h.original_cell hy i hd hf,h.patch_sum hy i hd hf]
  unfold m
  ring

theorem Tiled.rest (h : Tiled Y z I) (hy : UnitSet Y) (i : Fin (keys Y).card)
    (hd : dist ((mesh Y hy).mark i) z ≤ 40) :
    residual hy (modelRooms Y) i = 0 := by
  obtain ⟨c,hc⟩ := h.rest_atom hy i hd
  have hz := hc Set.univ MeasurableSet.univ
  rw [residual_zero hy (Subset.refl _),atom_total,mul_one] at hz
  apply VectorMeasure.ext
  intro F hf
  rw [hc F hf,← hz,zero_mul,zero_apply]

end Liu.Fold.Align

/-! ## RadialBounds — Absolute coefficient sums and model diameter bounds -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split

theorem abs_budget (hy : UnitSet Y) (hl : (mesh Y hy).Laws) (hv : V ∈ modelRooms Y) :
    (∑ p ∈ V, |actualCoef V p|) + |actualMass V| ≤ 2*Split.cap := by
  obtain ⟨hs,⟨D⟩,hw,_⟩ := room_data hv
  have h : (∑ p ∈ V, |actualCoef V p|) ≤ ∑ p ∈ V, (actualCoef V p + 2*bill V p) := by
    refine sum_le_sum fun p hp => ?_
    have hn : 0 ≤ bill V p := by
      rw [← debit_sum hy hv hp]
      exact sum_nonneg fun _ _ => debit_nn _ _ _ _
    have ht : 0 ≤ actualCoef V p + bill V p := by
      rw [actualCoef,bill,sub_add_cancel]
      have hb : 0 ≤ Oler.b := by linarith [b_bounds.1]
      exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) measureReal_nonneg)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [sum_add_distrib,← mul_sum] at h
  rw [abs_of_nonneg (D.actual_nonnegative hy hs hw hl),actualMass]
  have he := extent_bound hy hv
  unfold extent at he
  linarith only [he,h,mul_nonneg (by linarith [rho_bounds.1] : 0 ≤ rho)
    (measureReal_nonneg (μ := volume) (s := hull V))]

theorem volume_budget (hv : V ∈ modelRooms Y) :
    volume.real (hull V) ≤ volume.real (closedBall (0:Space) 2) := by
  have ht := measureReal_mono (μ := volume) (room_small hv) measure_closedBall_lt_top.ne
  rwa [Mesh.ball_vol] at ht

theorem narrow_room (hv : V ∈ modelRooms Y) : Narrow V := by
  obtain ⟨_,⟨D⟩,_⟩ := room_data hv
  intro p hp q hq
  by_cases hn : p = q
  · simp [hn];norm_num
  rcases D.ranges hp hq hn with h|h <;> linarith

theorem room_unit (hy : UnitSet Y) (hv : V ∈ modelRooms Y) : UnitSet V :=
  hy.mono (coe_subset.mpr (room_data hv).1)

theorem room_size (hv : V ∈ modelRooms Y) : V.Nonempty ∧ (V.card : ℝ) ≤ 6 := by
  obtain ⟨_,⟨D⟩,_⟩ := room_data hv
  rw [← card_pos]
  rcases D.size with h|h <;> rw [h] <;> norm_num

theorem same_edges (hv : V ∈ modelRooms X) (ht : V.image g ∈ modelRooms Y)
    (hi : Function.Injective g) (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q)
    (hm : ∀ a ∈ V, dist a (g a) ≤ s) (hs : s ≤ 0.1) :
    (63/50 ≤ ‖p-q‖ ∧ 63/50 ≤ ‖g p-g q‖) ∨ (‖p-q‖ ≤ 1.002 ∧ ‖g p-g q‖ ≤ 1.002) := by
  obtain ⟨_,⟨D⟩,_⟩ := room_data hv
  obtain ⟨_,⟨E⟩,_⟩ := room_data ht
  have hd := D.ranges hp hq hn
  have he := E.ranges (mem_image_of_mem g hp) (mem_image_of_mem g hq) (hi.ne hn)
  simp only [← dist_eq_norm] at hd he ⊢
  have ha := hm p hp
  have hb := hm q hq
  have hu := dist_triangle4 p (g p) (g q) q
  have hl := dist_triangle4 (g p) p q (g q)
  rw [dist_comm (g q) q] at hu
  rw [dist_comm (g p) p] at hl
  rcases hd with hd|hd <;> rcases he with he|he
  · exact .inr ⟨hd,he⟩
  · exfalso;linarith
  · exfalso;linarith
  exact .inl ⟨by linarith,by linarith⟩

end Liu.Fold.Align

/-! ## RadialRate — Construction of cone sections, perturbation bounds and local decompositions -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split

def maxVol (r : ℝ) := |rho| * (3/r * volume.real (closedBall (0:Space) 2))

def maxResponse (r : ℝ) := 8*Split.cap + 3*maxVol r + 12*coefRate 6 r

theorem coef_control (hr : 0 < r) (hv : V ∈ modelRooms X) :
    (V.card:ℝ) * coefRate V.card r ≤ 6 * coefRate 6 r := by
  have hu := vol_nn
  have h₁ : 0 ≤ sideRate r := by unfold sideRate;positivity
  have h₂ : 0 ≤ coefRate V.card r := by unfold coefRate;positivity
  have hn := (room_size hv).2
  apply (mul_le_mul_of_nonneg_right hn h₂).trans
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold coefRate
  norm_num only [Nat.cast_ofNat]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hn h₁) (abs_nonneg _))

theorem maxResponse_nn (hr : 0 < r) : 0 ≤ maxResponse r := by
  have hu := vol_nn
  have hc := cap_nn
  have hv : 0 ≤ volume.real (closedBall (0:Space) 2) := measureReal_nonneg
  unfold maxResponse maxVol coefRate sideRate
  positivity

theorem rate_control (hx : UnitSet X) (hl : (mesh X hx).Laws)
    (hv : V ∈ modelRooms X) (ht : V.image g ∈ modelRooms Y) (hr : 0 < r) :
    rateOf V g r ≤ maxResponse r := by
  have h₁ : variation (geometric V) ≤ 2*Split.cap :=
    var_bound (fun _ hf => geometric_cost hx hl hv hf)
  have h₂ : volRate V (V.image g) r ≤ maxVol r := by
    unfold volRate maxVol
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (max_le (volume_budget hv) (volume_budget ht)) (by positivity)) (abs_nonneg _)
  unfold rateOf responseRate maxResponse
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith only [h₁,h₂,coef_control hr hv,abs_budget hx hl hv]

theorem track_section (hx : UnitSet X) (hv : V ∈ modelRooms X)
    (hr : 0 < r) (hh : closedBall y r ⊆ hull V)
    (hp : p ∈ V) (hq : q ∈ V) (ho : o = (1/2:ℝ) • (p+q)) (hd : ‖p-q‖ ≤ 1.002) :
    Section V o 0.04 (r/50) := by
  refine ⟨?_,slice_ball (narrow_room hv) (at_mid hp hq ho) hr hh⟩
  rintro a ⟨ha,t,ht,hm⟩
  exact radial (room_unit hx hv) (narrow_room hv) hp hq ho hd ha ht hm

theorem track_vertex (hx : UnitSet X) (hv : V ∈ modelRooms X)
    (hr : 0 < r) (hh : closedBall y r ⊆ hull V) (hp : p ∈ V) :
    Section V p 0.04 (r/50) :=
  track_section hx hv hr hh hp hp (by module) (by rw [sub_self,norm_zero];norm_num)

theorem build_track (hx : UnitSet X) (hy : UnitSet Y)
    (hv : V ∈ modelRooms X) (ht : V.image g ∈ modelRooms Y)
    (hr : 0 < r) (hh : closedBall y r ⊆ hull V) (hh' : closedBall y r ⊆ hull (V.image g))
    (hi : Function.Injective g) (hm : ∀ p ∈ V, dist p (g p) ≤ s)
    (hs : 0 < s) (hs' : s ≤ 0.1) (hb : 2*s ≤ r/50) : Track V g s (r/50) 0.04 := by
  refine ⟨⟨by positivity,hs,hb,fun p hp => ⟨_,mem_image_of_mem g hp,hm p hp⟩,?_⟩,
    hi,hm,by norm_num,fun p hp => ⟨track_vertex hx hv hr hh hp,
      track_vertex hy ht hr hh' (mem_image_of_mem g hp)⟩,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact ⟨p,hp,by rw [dist_comm];exact hm p hp⟩
  intro p hp q hq hn
  rcases same_edges hv ht hi hp hq hn hm hs' with h|h
  · exact .inl h
  exact .inr ⟨track_section hx hv hr hh hp hq (avg_pair hn) h.1,
    track_section hy ht hr hh' (mem_image_of_mem g hp) (mem_image_of_mem g hq)
      (avg_pair (hi.ne hn)) h.2⟩

theorem Tiled.rooms (h : Tiled Y z I) (hy : UnitSet Y) : Rooms hy z I :=
  ⟨h.listed,fun _ => h.all_near hy,h.rest hy,fun _ he hd =>
    (h.no_edge hy he (hd.trans (by norm_num))).elim⟩

end Liu.Fold.Align

/-! ## RadialLayout — Checking a single configuration in fixed coordinates before pairing in the original coordinates -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

def Layout (u : Fin N → Space) (A₀ : Finset (Finset (Fin N))) (δ : ℝ) :=
  ∀ v : Fin N → Space, Function.Injective v → UnitSet (cloud v) →
    (∀ i, dist (v i) (u i) < δ) → Tiled (cloud v) 0 (houses A₀ v)

def Tilings (u : Fin N → Space) := ∃ A₀ δ, 0 < δ ∧ Layout u A₀ δ

theorem Layout.at_site (h : Layout u A₀ δ) (hx : UnitSet X) (a : Fin N ≃ ↥X)
    (ha : CloseTo u z a δ) : Tiled X z (houses A₀ (coords a)) := by
  let v := fun i => coords a i - z
  have hi : Function.Injective v := fun i j he =>
    a.injective (Subtype.ext (sub_left_inj.mp he))
  have hv : UnitSet (cloud v) := by
    intro p hp q hq hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    unfold v
    rw [sub_sub_sub_cancel_right]
    exact hx (a i).property (a j).property (fun he => hn (congrArg (· - z) he))
  have ht := h v hi hv ha
  let f := IsometryEquiv.addRight z
  have he (i) : f (v i) = coords a i := sub_add_cancel _ _
  have hh : (cloud v).image f = X := by
    rw [cloud,image_image,show f ∘ v = coords a from funext he]
    ext p
    constructor
    · intro hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact (a i).property
    intro hp
    exact mem_image.mpr ⟨a.symm ⟨p,hp⟩,mem_univ _,congrArg Subtype.val (a.apply_symm_apply _)⟩
  rw [← houses_move A₀ he]
  constructor
  · intro V hv
    obtain ⟨T,ht',rfl⟩ := mem_image.mp hv
    rw [← hh]
    exact room_move f (ht.listed ht')
  intro p hp
  obtain ⟨V,hv',hm⟩ := ht.full (p-z) (by rwa [mem_closedBall,dist_zero_right,← dist_eq_norm])
  refine ⟨_,mem_image_of_mem _ hv',?_⟩
  have hf : p-z ∈ f ⁻¹' hull (V.image f) := by rwa [hull_back]
  change p-z+z ∈ hull _ at hf
  rwa [sub_add_cancel] at hf

theorem center_sizes (h : Layout u A₀ δ) (hd : 0 < δ) (hu : Exact r u) :
    ∃ s : ℝ, 0 < s ∧ ∀ D ∈ A₀, ∃ c, closedBall c (2*s) ⊆ hull (D.image u) := by
  have ht := h u hu.inj hu.unit (fun i => by rwa [dist_self])
  exact fixed_sizes A₀ u (fun D hD => (room_data (ht.listed
    (mem_image_of_mem (fun D : Finset (Fin N) => D.image u) hD))).2.2.2.1)

theorem place_ball {D : Finset (Fin N)} (hr : 0 < r) (hc : closedBall p (2*r) ⊆ hull (D.image u))
    (a : Fin N ≃ ↥X) (ha : CloseTo u z a r) :
    closedBall (p+z) r ⊆ hull (D.image (coords a)) :=
  ball_stays (shifted_ball hc z) hr (hull_approx (room_near (v' := coords a) ha))

end Liu.Fold.Align

/-! ## RadialPlan — Constructing Plan from one geometric tiling for use in Theorem A -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

theorem min_law (h : Layout u A₀ δ) (hd : 0 < δ) (hu : Exact r u)
    (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus) : RoomLaw u := by
  obtain ⟨s,hpos,hball⟩ := center_sizes h hd hu
  let d := min δ (min (s/1000) 0.01)
  have h₁ : d ≤ δ := min_le_left ..
  have h₂ : d ≤ s/1000 := le_trans (min_le_right ..) (min_le_left ..)
  have h₃ : d ≤ 0.01 := le_trans (min_le_right ..) (min_le_right ..)
  have hmax := maxResponse_nn (show 0 < s/50 by positivity)
  refine ⟨d,(A₀.card:ℝ)*maxResponse (s/50)*10,by unfold d;positivity,by positivity,?_⟩
  intro z X Y hx hy a b ha hb e he he' hm
  obtain ⟨g,hg⟩ := extend_coords a b
  have H := h.at_site hx a (z := z) (fun i => (ha i).trans_le h₁)
  have H' := h.at_site hy b (z := z) (fun i => (hb i).trans_le h₁)
  have heq := houses_move A₀ hg
  have ht (V) (hv : V ∈ houses A₀ (coords a)) : V.image g ∈ modelRooms Y :=
    H'.listed (heq ▸ mem_image_of_mem (fun T : Finset Space => T.image g) hv)
  refine ⟨⟨houses A₀ (coords a),g,g.injective,H.rooms hx,by rw [heq];exact H'.rooms hy,
    s/50,0.04,?_,?_⟩⟩
  · intro V hv
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hv
    obtain ⟨c,hc⟩ := hball D hD
    have hu := place_ball hpos hc a (z := z) (fun i => (ha i).trans_le (by linarith : d ≤ s))
    have hu' := place_ball hpos hc b (z := z) (fun i => (hb i).trans_le (by linarith : d ≤ s))
    have heq' : (D.image (coords a)).image g = D.image (coords b) := by
      rw [image_image,show g ∘ coords a = coords b from funext hg]
    rw [← heq'] at hu'
    have hm' (p) (hp : p ∈ D.image (coords a)) : dist p (g p) ≤ 10*e := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      rw [hg i]
      exact hm i
    have ht' : closedBall (c+z) (s/50) ⊆ closedBall (c+z) s :=
      closedBall_subset_closedBall (by linarith)
    exact ⟨(room_size (H.listed hv)).1,build_track hx hy (H.listed hv) (ht _ hv) hpos hu hu'
      g.injective hm' (by positivity) (by linarith) (by linarith),c+z,ht'.trans hu,ht'.trans hu'⟩
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  refine (sum_le_sum (fun V hv => rate_control hx (Link.mesh_laws hw hs hx)
    (H.listed hv) (ht V hv) (show 0 < s/50 by positivity))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) hmax

def TilingCriterion : Prop :=
  ∃ r : ℝ, 55 ≤ r ∧ ∀ N ≤ Mesh.siteCap (r+4), ∀ u : Fin N → Space,
    Exact r u → Covered r u → (Twelve r u ∨ Crowded r u) → Tilings u

theorem from_tilings {r₀ s₀ : ℝ} (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (h : TilingCriterion) : Rim.Estimate r₀ s₀ := by
  obtain ⟨r,h₁,H⟩ := h
  refine from_rooms hw hs hr hrs ⟨r,h₁,?_⟩
  intro N hN u hu hc ht
  obtain ⟨A₀,δ,hδ,hh⟩ := H N hN u hu hc ht
  exact min_law hh hδ hu hw hs

end Liu.Fold.Align

/-! ## RadialFace — Indices on a common support plane from a nearest point in a finite union of hulls -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}
variable {D E G : Finset (Fin N)}

abbrev patch (u : Fin N → Space) (D : Finset (Fin N)) := poly (D.image u)
def tiles (u : Fin N → Space) (A₀ : Finset (Finset (Fin N))) : Set Space :=
  ⋃ D ∈ A₀, patch u D

theorem patch_mono (h : D ⊆ E) : patch u D ⊆ patch u E :=
  convexHull_mono (coe_subset.mpr (image_mono _ h))

theorem patch_near (u u' : Fin N → Space) (D : Finset (Fin N)) :
    Approx (patch u D) (patch u' D) (dist u u') := by
  apply hull_approx
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact ⟨_,mem_image_of_mem u' hi,dist_le_pi_dist u u' i⟩

def Level (u : Fin N → Space) (E : Finset (Fin N)) (n q : Space) :=
  ∀ p ∈ patch u E, ⟪n,p-q⟫ = 0

theorem level_hull (h : ∀ i ∈ E, ⟪n,u i-q⟫ = 0) : Level u E n q := by
  intro p hp
  obtain ⟨w,hw,ha,hb⟩ := Finset.mem_convexHull'.mp hp
  have he : (∑ x ∈ E.image u, w x • (x-q)) = p-q := by
    rw [show (∑ x ∈ E.image u, w x • (x-q)) =
      ∑ x ∈ E.image u, (w x • x - w x • q) by simp only [smul_sub],
      sum_sub_distrib,hb,← sum_smul,ha,one_smul]
  rw [← he,inner_sum]
  apply sum_eq_zero
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [real_inner_smul_right,h i hi,mul_zero]

theorem select_face (hq : q ∈ patch u D) (h : ∀ p ∈ patch u D, ⟪n,p-q⟫ ≤ 0) :
    ∃ E ⊆ D, E.Nonempty ∧ q ∈ patch u E ∧ Level u E n q := by
  let E := D.filter fun i => ⟪n,u i-q⟫ = 0
  obtain ⟨w,hw,ha,hb⟩ := Finset.mem_convexHull'.mp hq
  have hz : ∑ x ∈ D.image u, w x • (x-q) = 0 := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,ha,hb,one_smul,sub_self]
  have hh : ∑ x ∈ D.image u, ⟪n,w x • (x-q)⟫ = 0 := by rw [← inner_sum,hz,inner_zero_right]
  have hn : ∀ x ∈ D.image u, ⟪n,w x • (x-q)⟫ ≤ 0 := by
    intro x hx
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (hw _ hx) (h _ (subset_convexHull ℝ _ hx))
  have hc (x) (hx : x ∈ D.image u) (he : x ∉ E.image u) : w x = 0 := by
    have ht := (sum_eq_zero_iff_of_nonpos hn).mp hh _ hx
    rw [real_inner_smul_right] at ht
    apply (mul_eq_zero.mp ht).resolve_right
    intro ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact he (mem_image_of_mem _ (mem_filter.mpr ⟨hi,ha⟩))
  have hs : E.image u ⊆ D.image u := image_mono _ (filter_subset _ _)
  have he : q ∈ patch u E := Finset.mem_convexHull'.mpr ⟨w,fun _ hp => hw _ (hs hp),
    (sum_subset hs hc).trans ha,(sum_subset hs (f := fun x => w x • x)
      (fun x hx h' => by rw [hc x hx h',zero_smul])).trans hb⟩
  refine ⟨E,filter_subset ..,?_,he,level_hull (fun _ hi => (mem_filter.mp hi).2)⟩
  by_contra hE
  rw [not_nonempty_iff_eq_empty.mp hE] at he
  simp [patch,poly] at he

theorem at_projection (hd : IsMinOn (fun w => ‖x-w‖) (tiles u A₀) q)
    (hD : D ∈ A₀) (hq : q ∈ patch u D) :
    ∀ p ∈ patch u D, ⟪x-q,p-q⟫ ≤ 0 := by
  let : Nonempty ↥(convexHull ℝ (D.image u : Set Space)) := ⟨⟨q,hq⟩⟩
  apply (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hq).mp
  exact le_antisymm (le_ciInf fun p => hd (Set.mem_iUnion₂.mpr ⟨D,hD,p.property⟩))
    (ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩;exact norm_nonneg _⟩ (⟨q,hq⟩ : ↥(patch u D)))

end Liu.Fold.Align

/-! ## RadialStar — Neighborhood coverage at interior vertices prevents gaps after small perturbations -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}
variable {D E G : Finset (Fin N)}

def Star (u : Fin N → Space) (A₀ : Finset (Finset (Fin N))) (E : Finset (Fin N)) :=
  ∃ c ∈ patch u E, ∃ t : ℝ, 0 < t ∧
    ∀ p ∈ closedBall c t, ∃ D ∈ A₀, E ⊆ D ∧ p ∈ patch u D

theorem margin_contra (hn : 0 < ‖n‖) (ht : 2*e < t) (he : 0 ≤ e)
    (h₀ : ⟪n,p-q⟫ = 0) (h₁ : ⟪n,y-q⟫ ≤ 0)
    (hp : dist z p ≤ e) (hy : dist ((t/‖n‖) • n+z) y ≤ e) : False := by
  have hpos : 0 < t := by linarith
  have aux {a b : Space} (hh : dist a b ≤ e) : ⟪n,a-b⟫ ≤ ‖n‖*e :=
    (real_inner_le_norm n (a-b)).trans (mul_le_mul_of_nonneg_left
      ((dist_eq_norm a b).symm.trans_le hh) hn.le)
  have h₂ := aux (a := p) (b := z) (by rwa [dist_comm])
  have h₃ := aux hy
  rw [inner_sub_right] at h₀ h₁ h₂ h₃
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
    div_mul_cancel₀ _ hn.ne'] at h₃
  nlinarith only [h₀,h₁,h₂,h₃,mul_lt_mul_of_pos_left ht hn]

theorem Star.exclude (h : Star u A₀ E) :
    ∀ᶠ v in 𝓝 u, ∀ x q : Space, IsMinOn (fun w => ‖x-w‖) (tiles v A₀) q →
      q ∈ patch v E → Level v E (x-q) q → x = q := by
  obtain ⟨c,hc,t,ht,h⟩ := h
  filter_upwards [Metric.ball_mem_nhds u (show 0 < t/2 by positivity)] with v hv
  intro x q hmin hq hl
  by_contra hn
  have hd : 0 < ‖x-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let y := (t/‖x-q‖) • (x-q)+c
  have hy : y ∈ closedBall c t := by
    unfold y
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hd.ne']
  obtain ⟨D,hD,he,hw⟩ := h y hy
  obtain ⟨p,hp,hp'⟩ := patch_near u v E c hc
  obtain ⟨b,hb,hb'⟩ := patch_near u v D y hw
  have hh := at_projection hmin hD (patch_mono he hq) b hb
  exact margin_contra hd (show 2*dist u v < t by
    linarith [mem_ball.mp hv,dist_comm u v]) dist_nonneg (hl p hp) hh hp' hb'

def Charted (u : Fin N → Space) (A₀ : Finset (Finset (Fin N))) :=
  closedBall (0:Space) 43 ⊆ tiles u A₀ ∧
  ∀ D ∈ A₀, ∀ E ⊆ D, E.Nonempty → (∃ i ∈ E, ‖u i‖ ≤ 47) → Star u A₀ E

theorem Charted.preserves (h : Charted u A₀) :
    ∀ᶠ v in 𝓝 u, houses A₀ v ⊆ modelRooms (cloud v) → Tiled (cloud v) 0 (houses A₀ v) := by
  have hstar : ∀ᶠ v in 𝓝 u, ∀ E : Finset (Fin N), Star u A₀ E →
      ∀ x q : Space, IsMinOn (fun w => ‖x-w‖) (tiles v A₀) q →
      q ∈ patch v E → Level v E (x-q) q → x = q := by
    apply eventually_all.mpr
    intro E
    by_cases hs : Star u A₀ E
    · exact hs.exclude.mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hs h).elim
  filter_upwards [hstar,Metric.ball_mem_nhds u (show (0:ℝ) < 1 by norm_num)] with v hv hv'
  intro hrooms
  refine ⟨hrooms,?_⟩
  intro x hx
  obtain ⟨G,hG,hx'⟩ := Set.mem_iUnion₂.mp (h.1 hx)
  obtain ⟨y,hy,hxy⟩ := patch_near u v G x hx'
  have hy' : y ∈ tiles v A₀ := Set.mem_iUnion₂.mpr ⟨G,hG,hy⟩
  have hc : IsCompact (tiles v A₀) := A₀.isCompact_biUnion
    (fun G _ => (G.image v).finite_toSet.isCompact_convexHull ℝ)
  obtain ⟨q,hq,hm⟩ := hc.exists_isMinOn ⟨y,hy'⟩ (f := fun w => ‖x-w‖) (by fun_prop)
  obtain ⟨D,hD,hq'⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨E,he,hen,hep,hl⟩ := select_face hq' (at_projection hm hD hq')
  have hd : D.image v ∈ houses A₀ v := mem_image_of_mem _ hD
  have hsmall : ∃ i ∈ E, ‖u i‖ ≤ 47 := by
    obtain ⟨i,hi⟩ := hen
    refine ⟨i,hi,?_⟩
    have hp : v i ∈ patch v D := subset_convexHull ℝ _ (mem_image_of_mem v (he hi))
    have h₁ := poly_radius (narrow_room (hrooms hd)) hp hq'
    have h₂ : ‖x-q‖ ≤ ‖x-y‖ := hm hy'
    rw [← dist_eq_norm] at h₁
    rw [← dist_eq_norm,← dist_eq_norm] at h₂
    rw [← dist_zero_right]
    linarith [dist_triangle4 (u i) (v i) q 0,dist_triangle_left q (0:Space) x,
      dist_comm q x,dist_comm (0:Space) x,mem_closedBall.mp hx,dist_le_pi_dist u v i,
      dist_comm u v,mem_ball.mp hv']
  rw [hv E (h.2 D hD E he hen hsmall) x q hm hep hl]
  exact ⟨_,hd,hq'⟩

end Liu.Fold.Align
