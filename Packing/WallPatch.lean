module

public import Packing.UpperFlux

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace Topology

/-! ## WallCenter — Strict empty balls for nearly regular triangular walls by solving for the circumcenter -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter
variable {Y S T : Finset Space} {p q u v w x y z : Space} {d r : ℝ} {a b : Space → ℝ}


def Wall (Y S : Finset Space) :=
  S ⊆ Y ∧ S.card = 3 ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ‖p-q‖ ≤ 1.001

theorem coefficients {A B C : ℝ} (ha : 1 ≤ A ∧ A ≤ 1.003) (hb : 1 ≤ B ∧ B ≤ 1.003)
    (hc : 1 ≤ A+B-2*C ∧ A+B-2*C ≤ 1.003) :
    ∃ i j : ℝ, 0 < i ∧ 0 < j ∧ i+j < 0.68 ∧
      2*(i*A+j*C) = A ∧ 2*(i*C+j*B) = B := by
  have h₁ : 0.498 ≤ C := by linarith
  have h₂ : C ≤ 0.503 := by linarith
  have h₃ : 0.746 ≤ A*B-C^2 := by nlinarith [mul_le_mul ha.1 hb.1 zero_le_one (by linarith)]
  let m := 2*(A*B-C^2)
  have hm : 0 < m := by unfold m;linarith
  refine ⟨B*(A-C)/m,A*(B-C)/m,div_pos (mul_pos (by linarith) (by linarith)) hm,
    div_pos (mul_pos (by linarith) (by linarith)) hm,?_,?_,?_⟩
  · rw [← add_div,div_lt_iff₀ hm]
    have h₄ : B*(A-C) ≤ 1.003*0.505 := by
      apply mul_le_mul hb.2 <;> linarith
    have h₅ : A*(B-C) ≤ 1.003*0.505 := by
      apply mul_le_mul ha.2 <;> linarith
    unfold m;linarith
  · field_simp;unfold m;ring
  · field_simp;unfold m;ring

theorem location (hu : 1 ≤ ‖u‖^2 ∧ ‖u‖^2 ≤ 1.003)
    (hv : 1 ≤ ‖v‖^2 ∧ ‖v‖^2 ≤ 1.003)
    (hw : 1 ≤ ‖u-v‖^2 ∧ ‖u-v‖^2 ≤ 1.003) :
    ∃ i j : ℝ, 0 < i ∧ 0 < j ∧ i+j < 0.68 ∧
      let z := i • u+j • v
      ‖z‖^2 < 0.35 ∧ ‖u-z‖^2 = ‖z‖^2 ∧ ‖v-z‖^2 = ‖z‖^2 := by
  rw [norm_sub_sq_real] at hw
  obtain ⟨i,j,hi,hj,hs,h₁,h₂⟩ := coefficients (C := ⟪u,v⟫) hu hv (by constructor <;> linarith)
  let z := i • u+j • v
  have h₃ : 2*⟪u,z⟫ = ‖u‖^2 := by
    rw [show z = i • u+j • v from rfl,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq];exact h₁
  have h₄ : 2*⟪v,z⟫ = ‖v‖^2 := by
    unfold z
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_comm u v];exact h₂
  refine ⟨i,j,hi,hj,hs,?_,?_,?_⟩
  · change ‖z‖^2 < 0.35
    have h : ‖z‖^2 = i*⟪u,z⟫ + j*⟪v,z⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => lhs;unfold z
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    nlinarith only [hs,h,hi,hj,mul_le_mul_of_nonneg_left hu.2 hi.le,
      mul_le_mul_of_nonneg_left hv.2 hj.le,congrArg (i * ·) h₃,congrArg (j * ·) h₄]
  · change ‖u-z‖^2 = ‖z‖^2
    rw [norm_sub_sq_real];linarith
  · change ‖v-z‖^2 = ‖z‖^2
    rw [norm_sub_sq_real];linarith

theorem center_exists (hy : UnitSet Y) (h : Wall Y S) :
    ∃ z d, z ∈ convexHull ℝ (S : Set Space) ∧ d < 0.35 ∧ ∀ p ∈ S, ‖p-z‖^2 = d := by
  obtain ⟨hs,hc,hd⟩ := h
  have hu (p) (hp : p ∈ S) (q) (hq : q ∈ S) (hn : p ≠ q) :
      1 ≤ ‖p-q‖^2 ∧ ‖p-q‖^2 ≤ 1.003 :=
    ⟨hy (hs hp) (hs hq) hn,by nlinarith [hd p hp q hq hn,norm_nonneg (p-q)]⟩
  obtain ⟨p,q,v,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp hc
  have hp : p ∈ ({p,q,v} : Finset Space) := by simp
  have hq : q ∈ ({p,q,v} : Finset Space) := by simp
  have hv : v ∈ ({p,q,v} : Finset Space) := by simp
  obtain ⟨i,j,hi,hj,hh,hl,he,hf⟩ := location (hu q hq p hp h₁.symm) (hu v hv p hp h₂.symm)
    (by rw [sub_sub_sub_cancel_right];exact hu q hq v hv h₃)
  let z := i • (q-p)+j • (v-p)
  refine ⟨z+p,‖z‖^2,?_,hl,?_⟩
  · refine Finset.mem_convexHull'.mpr ⟨fun x => if x = p then 1-i-j else if x = q then i else j,
      fun x hx => ?_,?_,?_⟩
    · dsimp only;split_ifs <;> linarith
    · rw [sum_insert (by simp [h₁,h₂]),sum_pair h₃]
      simp [h₁.symm,h₂.symm,h₃.symm]
    · rw [sum_insert (by simp [h₁,h₂]),sum_pair h₃]
      simp [h₁.symm,h₂.symm,h₃.symm,z];module
  intro x hx
  rw [add_comm z p,← sub_sub]
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · simp
  · exact he
  exact hf

end Liu.Fold.Chamber

/-! ## WallWeights — The strict empty-ball gap gives unique normalized power weights on the wall -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter
variable {Y S T : Finset Space} {p q u v w x y z : Space} {d r : ℝ} {a b : Space → ℝ}


theorem outside_gap (hy : UnitSet Y) (hs : S ⊆ Y) (hz : z ∈ convexHull ℝ (S : Set Space))
    (hd : ∀ p ∈ S, ‖p-z‖^2 = d) (hq : q ∈ Y) (hn : q ∉ S) :
    1-d ≤ ‖q-z‖^2 := by
  let A := {x : Space | 1-d ≤ 2*⟪x,z⟫ - 2*⟪x,q⟫ + ‖q‖^2 - ‖z‖^2}
  have h : (S : Set Space) ⊆ A := by
    intro p hp
    have he := hd _ hp
    have hh := hy (hs hp) hq (fun h => hn (h ▸ hp))
    rw [norm_sub_sq_real] at he hh
    change 1-d ≤ 2*⟪p,z⟫ - 2*⟪p,q⟫ + ‖q‖^2 - ‖z‖^2
    linarith only [he,hh]
  have hc : Convex ℝ A := by
    intro x hx y hy a b ha hb he
    simp only [A,Set.mem_ofPred_eq,inner_add_left,real_inner_smul_left] at hx hy ⊢
    linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun t => t*(1-d-‖q‖^2+‖z‖^2)) he]
  have he := convexHull_min h hc hz
  simp only [A,Set.mem_ofPred_eq,real_inner_self_eq_norm_sq] at he
  rw [norm_sub_rev,norm_sub_sq_real]
  linarith only [he]

theorem Wall.strict (h : Wall Y S) (hy : UnitSet Y) :
    ∃ z d, Power.Empty Y S z d ∧ d < R^2 ∧ ∀ p ∈ Y, p ∉ S → d < ‖p-z‖^2 := by
  obtain ⟨z,d,hz,hd,hm⟩ := center_exists hy h
  have ht : d < R^2 := by linarith [R_sq]
  have hh (p) (hp : p ∈ Y) (hn : p ∉ S) : d < ‖p-z‖^2 :=
    lt_of_lt_of_le (by linarith : d < 1-d) (outside_gap hy h.1 hz hm hp hn)
  refine ⟨z,d,⟨h.1,card_pos.mp (by rw [h.2.1];decide),ht.le,hm,?_⟩,ht,hh⟩
  intro p hp
  by_cases hn : p ∈ S
  · exact (hm _ hn).symm.le
  exact (hh _ hp hn).le

theorem Wall.pin (h : Wall Y S) (hy : UnitSet Y) (hx : x ∈ convexHull ℝ (S : Set Space))
    (hw : Weights Y x w a) : (∑ p ∈ Y, a p) = 1 ∧ supp Y a ⊆ S := by
  obtain ⟨z,d,he,hd,hg⟩ := h.strict hy
  obtain ⟨b,hb,_⟩ := he.hull hx
  have ha := hw.move ((hb.minimal w).antisymm (hw.minimal z))
  constructor
  · by_contra hn
    exact hd.ne ((he.radius x).symm.trans (ha.boundary hn))
  intro p hp
  obtain ⟨hp,hn⟩ := mem_filter.mp hp
  by_contra hi
  exact (hg _ hp hi).ne ((he.radius x).symm.trans (ha.tight _ hp hn.ne').symm)

theorem Wall.least (h : Wall Y S) (hy : UnitSet Y) (hx : x ∈ convexHull ℝ (S : Set Space))
    (hw : Weights Y x w a) : Least Y x w a :=
  ⟨hw,fun _ hb => ((h.pin hy hx hw).1.trans (h.pin hy hx hb).1.symm).le⟩

theorem Wall.unique (h : Wall Y S) (hy : UnitSet Y) (hx : x ∈ convexHull ℝ (S : Set Space))
    (hw : Weights Y x w a) (hz : Weights Y x z b) (hp : p ∈ Y) : a p = b p :=
  (h.least hy hx hw).unique hy (h.least hy hx hz) hp

theorem Wall.region (h : Wall Y S) (hy : UnitSet Y) (hx : x ∈ convexHull ℝ (S : Set Space))
    (hr : x ∈ Power.region Y T) : T ⊆ S ∧ x ∈ convexHull ℝ (T : Set Space) := by
  obtain ⟨_,w,a,hw,rfl⟩ := hr
  have hh := h.pin hy hx hw.1
  exact ⟨hh.2,hw.1.convex hh.1⟩

end Liu.Fold.Chamber

/-! ## WallBlend — Comparing weights on the wall by extension along radii and cell vertices -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter
variable {Y S T : Finset Space} {p q u v w x y z : Space} {d r : ℝ} {a b : Space → ℝ}


theorem extend_interior {U : Set Space} (hx : x ∈ interior U) (p : Space) :
    ∃ y ∈ U, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = t • p+(1-t) • y := by
  let f := fun t : ℝ => (1-t)⁻¹ • (x-t • p)
  have he : f 0 = x := by simp [f]
  have hc : ContinuousAt f 0 := by unfold f;fun_prop (disch := norm_num)
  have hh := hc.continuousWithinAt (s := Set.Ioi (0:ℝ))
  rw [ContinuousWithinAt,he] at hh
  obtain ⟨t,ht,h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and
    (hh.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
  refine ⟨_,h,t,ht.1,ht.2,?_⟩
  unfold f
  rw [smul_inv_smul₀ (sub_pos.mpr ht.2).ne',add_sub_cancel]

theorem blend (he : Power.Empty Y T w d) (ha : Weights Y y w a) (hp : p ∈ T)
    (ht : 0 < r) (ht' : r < 1) (hx : x = r • p+(1-r) • y) :
    ∃ b, Weights Y x w b ∧ 0 < b p := by
  let b := fun q => (if p = q then r else 0) + (1-r)*a q
  have hp' := he.sub hp
  have hl := sub_pos.mpr ht'
  have hm : ∑ q ∈ Y, b q = r+(1-r)*(∑ q ∈ Y, a q) := by
    unfold b
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left hp',← mul_sum]
  refine ⟨b,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro q hq
    exact add_nonneg (by split <;> linarith) (mul_nonneg hl.le (ha.pos q hq))
  · rw [hm]
    linarith only [mul_le_mul_of_nonneg_left ha.mass hl.le]
  · intro hn
    rw [he.radius x,← he.radius y]
    apply ha.boundary
    intro h
    exact hn (by rw [hm,h];ring)
  · intro q hq hn
    rw [he.radius x]
    by_cases h : p = q
    · subst q; exact he.on _ hp
    exact (ha.tight q hq (fun ha' => hn (by simp [b,h,ha']))).trans (he.radius y)
  · have h (q) : b q • (q-w) = (if p = q then r • (p-w) else 0) +
        (1-r) • (a q • (q-w)) := by
      by_cases he : p = q
      · subst q;simp [b,add_smul,mul_smul]
      simp [b,he,mul_smul]
    simp_rw [h]
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left hp',← smul_sum,ha.repr,hx];module
  · exact add_pos_of_pos_of_nonneg (by simp [ht]) (mul_nonneg hl.le (ha.pos p hp'))

theorem shrink (he : Power.Empty Y T w (R^2)) (ha : Weights Y y w a)
    (ht : 0 < r) (ht' : r < 1) (hx : x = r • w+(1-r) • y) :
    ∃ b, Weights Y x w b ∧ (∑ p ∈ Y, b p) < 1 := by
  have h := sub_pos.mpr ht'
  have hm : (∑ p ∈ Y, (1-r)*a p) < 1 := by
    rw [← mul_sum];linarith only [ht,mul_le_mul_of_nonneg_left ha.mass h.le]
  refine ⟨fun p => (1-r)*a p,⟨fun p hp => mul_nonneg h.le (ha.pos p hp),hm.le,
    fun _ => he.radius x,?_,?_⟩,hm⟩
  · intro p hp hn
    exact (ha.tight p hp (right_ne_zero_of_mul hn)).trans ((he.radius y).trans (he.radius x).symm)
  · simp_rw [mul_smul]
    rw [← smul_sum,ha.repr,hx];module

end Liu.Fold.Chamber

/-! ## WallSeparation — Open interiors of power cells avoid every wall -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter
variable {Y S T : Finset Space} {p q u v w x y z : Space} {d r : ℝ} {a b : Space → ℝ}


namespace Wall
variable (h : Wall Y S) (hy : UnitSet Y)
include h hy

theorem no_region (hc : T.card ≤ 2) (hx : x ∈ convexHull ℝ (S:Set Space)) :
    x ∉ interior (Power.region Y T) := by
  intro hi
  obtain ⟨p,hp,hp'⟩ : ∃ p ∈ S, p ∉ T := by
    by_contra! hn
    have hh := card_le_card (show S ⊆ T from fun _ ha => hn _ ha)
    linarith [h.2.1]
  obtain ⟨z,d,he,_⟩ := h.strict hy
  obtain ⟨a,ha,_⟩ := he.hull hx
  let f := fun t : ℝ => t • p+(1-t) • x
  have hh := (show Continuous f by unfold f;fun_prop).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  rw [ContinuousWithinAt,show f 0 = x by simp [f]] at hh
  have hh' : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,_,w,b,hb,hs⟩ := (hh'.and (hh.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
  obtain ⟨c,hc,hc'⟩ := blend he ha hp ht.1 ht.2 (show f t = _ from rfl)
  have hu : f t ∈ convexHull ℝ (S:Set Space) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ hp) hx ht.1.le (sub_nonneg.mpr ht.2.le)
      (by ring)
  rw [h.unique hy hu hc hb.1 (h.1 hp)] at hc'
  exact hp' (hs ▸ (show p ∈ supp Y b from mem_filter.mpr ⟨h.1 hp,hc'⟩))

theorem no_shape (hc : Cell Y T w) (hx : x ∈ convexHull ℝ (S:Set Space)) :
    x ∉ interior (shape T w) := by
  intro hi
  rcases hc with ⟨ht,he,_⟩|⟨ht,d,_,he⟩
  · rw [shape,ite_eq_left ht] at hi
    obtain ⟨y,hy',r,hr,hr',heq⟩ := extend_interior hi w
    obtain ⟨a,ha,_⟩ := he.cone hy'
    obtain ⟨b,hb,hh⟩ := shrink he ha hr hr' heq
    exact hh.ne (h.pin hy hx hb).1
  rw [shape,ite_eq_right (show T.card ≠ 3 by omega)] at hi
  obtain ⟨p,hp,hp'⟩ : ∃ p ∈ T, p ∉ S := by
    by_contra! hn
    have hh := card_le_card (show T ⊆ S from fun _ ha => hn _ ha)
    linarith [h.2.1]
  obtain ⟨y,hy',r,hr,hr',heq⟩ := extend_interior hi p
  obtain ⟨a,ha,_⟩ := he.hull hy'
  obtain ⟨b,hb,hh⟩ := blend he ha hp hr hr' heq
  exact hp' ((h.pin hy hx hb).2 (mem_filter.mpr ⟨he.sub hp,hh⟩))

theorem avoids {k : Key} (hk : Valid Y k) :
    Disjoint (convexHull ℝ (S:Set Space)) (interior (body Y k)) := by
  apply Set.disjoint_left.mpr
  intro x hx
  obtain ⟨T,_|w⟩ := k
  · exact h.no_region hy (show T.card ≤ 2 from hk.2.2.1) hx
  exact h.no_shape hy hk hx

theorem avoids_mesh (i : Fin (keys Y).card) :
    Disjoint (convexHull ℝ (S:Set Space)) (interior ((mesh Y hy).bulk.body i)) :=
  h.avoids hy (idx_valid hy i)

theorem avoids_ray (hp : p ∈ Y) (hz : z ∈ clear Y p) (ht : 0 < r) (hu : r < 1) :
    r • (z-p)+p ∉ convexHull ℝ (S:Set Space) := by
  intro hx
  obtain ⟨a,ha,_,hn⟩ := ray_cert hp hz ht hu (show r • (z-p)+p-p = r • (z-p) from
    add_sub_cancel_right ..)
  exact hn (h.pin hy hx ha).1

end Wall
end Liu.Fold.Chamber

/-! ## WallComponents — Labeling exposed one-site directions by wall components along entire open rays -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter
variable {Y S T : Finset Space} {p q u v w x y z : Space} {d r : ℝ} {a b : Space → ℝ}


def walls (Y : Finset Space) := Y.powerset.filter (Wall Y)
def freeSpace (Y : Finset Space) :=
  (⋃ S ∈ walls Y, convexHull ℝ (S:Set Space))ᶜ
def room (Y : Finset Space) (z : Space) := connectedComponentIn (freeSpace Y) z

theorem open_free (Y : Finset Space) : IsOpen (freeSpace Y) :=
  (isClosed_biUnion_finset fun S _ => (S.finite_toSet.isCompact_convexHull ℝ).isClosed).isOpen_compl

theorem room_open (Y : Finset Space) (z : Space) : IsOpen (room Y z) :=
  (open_free Y).connectedComponentIn

theorem free_iff : x ∈ freeSpace Y ↔ ∀ S, Wall Y S → x ∉ convexHull ℝ (S:Set Space) := by
  constructor
  · intro hx S h h'
    exact hx (Set.mem_iUnion₂.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩,h'⟩)
  intro h hx
  obtain ⟨S,hS,hx⟩ := Set.mem_iUnion₂.mp hx
  exact h S (mem_filter.mp hS).2 hx

theorem mesh_free (hy : UnitSet Y) (i : Fin (keys Y).card) :
    interior ((mesh Y hy).bulk.body i) ⊆ freeSpace Y :=
  fun _ hx => free_iff.mpr fun _ h hw => Set.disjoint_left.mp (h.avoids_mesh hy i) hw hx

theorem clear_free (hy : UnitSet Y) (hz : z ∈ clear Y p) : z ∈ freeSpace Y := by
  have h : Weights Y z z (fun _ => 0) :=
    ⟨fun _ _ => le_rfl,by simp,fun _ => radius_max _ hz.2,by simp,by simp⟩
  refine free_iff.mpr fun S hw hx => ?_
  simpa using (hw.pin hy hx h).1

theorem radial_room (hy : UnitSet Y) (hp : p ∈ Y) (hz : z ∈ clear Y p)
    (ht : 0 < r) (hu : r ≤ 1) : r • (z-p)+p ∈ room Y z := by
  let f := fun t : ℝ => t • (z-p)+p
  have hh : IsPreconnected (f '' Set.Ioc 0 1) := isPreconnected_Ioc.image _
    (show Continuous f by unfold f;fun_prop).continuousOn
  have h₁ : z ∈ f '' Set.Ioc 0 1 := ⟨1,⟨zero_lt_one,le_rfl⟩,by simp [f]⟩
  apply hh.subset_connectedComponentIn h₁ _ (Set.mem_image_of_mem f ⟨ht,hu⟩)
  rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
  rcases ht'.eq_or_lt with h|h
  · subst t;simpa [f] using clear_free hy hz
  exact free_iff.mpr fun _ hS => hS.avoids_ray hy hp hz ht h

def sectionAt (Y : Finset Space) (p : Space) (U : Set Space) := clear Y p ∩ U
def rooms (Y : Finset Space) (p : Space) := room Y '' clear Y p

theorem room_unique {U : Set Space} (hu : U ∈ rooms Y p) (hz : z ∈ U) : U = room Y z := by
  obtain ⟨x,_,rfl⟩ := hu
  exact connectedComponentIn_eq hz

theorem finite_rooms (hy : UnitSet Y) (p : Space) : (rooms Y p).Finite := by
  have hc : IsCompact (clear Y p) :=
    (isCompact_sphere p R).of_isClosed_subset (clear_closed ..) (fun _ hz => hz.1)
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover (room Y) (room_open Y)
    (fun z hz => Set.mem_iUnion.mpr ⟨z,mem_connectedComponentIn (clear_free hy hz)⟩)
  refine (F.finite_toSet.image (room Y)).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,hh⟩ := Set.mem_iUnion₂.mp (hF hz)
  exact ⟨x,hx,connectedComponentIn_eq hh⟩

def labels (hy : UnitSet Y) (p : Space) := (finite_rooms hy p).toFinset
theorem label_iff (hy : UnitSet Y) {U : Set Space} : U ∈ labels hy p ↔ U ∈ rooms Y p :=
  Set.Finite.mem_toFinset _

theorem partition (hy : UnitSet Y) (p : Space) :
    (⋃ U ∈ labels hy p, sectionAt Y p U) = clear Y p ∧
    (labels hy p : Set (Set Space)).PairwiseDisjoint (sectionAt Y p) ∧
    ∀ U ∈ labels hy p, MeasurableSet (sectionAt Y p U) := by
  refine ⟨?_,?_,?_⟩
  · ext z
    rw [Set.mem_iUnion₂]
    exact ⟨by rintro ⟨_,_,h⟩;exact h.1,fun h =>
      ⟨room Y z,(label_iff hy).mpr ⟨z,h,rfl⟩,h,mem_connectedComponentIn (clear_free hy h)⟩⟩
  · intro U hu V hv hn
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => hn
      ((room_unique ((label_iff hy).mp hu) h₁.2).trans
        (room_unique ((label_iff hy).mp hv) h₂.2).symm)
  intro U hu
  obtain ⟨z,_,rfl⟩ := (label_iff hy).mp hu
  exact (clear_closed ..).measurableSet.inter (room_open ..).measurableSet

end Liu.Fold.Chamber

/-! ## WallPatch — Decomposing one-site cells and surface charges over the same finite components -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter
variable {Y S T : Finset Space} {p q u v w x y z : Space} {d r : ℝ} {a b : Space → ℝ}


open Oler.Rays
variable {F U : Set Space}

theorem radial_mem (hy : UnitSet Y) (hp : p ∈ Y) (hx : x ∈ region Y {p}) (hn : x ≠ p) :
    ∃ z ∈ clear Y p, x ∈ room Y z := by
  obtain ⟨_,z,a,h,hs⟩ := hx
  obtain ⟨hz,he,ha,ha'⟩ := h.1.one_site hs hn
  have h₁ := radial_room hy hp hz (sub_pos.mpr ha') (sub_le_self _ ha.le)
  rw [← he,sub_add_cancel] at h₁
  exact ⟨z,hz,h₁⟩

theorem rooms_disjoint (hy : UnitSet Y) (p : Space) :
    (labels hy p : Set (Set Space)).PairwiseDisjoint id := by
  intro U hu V hv hn
  exact Set.disjoint_left.mpr fun _ h₁ h₂ => hn
    ((room_unique ((label_iff hy).mp hu) h₁).trans (room_unique ((label_iff hy).mp hv) h₂).symm)

theorem room_meas (hy : UnitSet Y) (hu : U ∈ labels hy p) : MeasurableSet U := by
  obtain ⟨x,_,rfl⟩ := (label_iff hy).mp hu
  exact (room_open ..).measurableSet

theorem room_sum (hy : UnitSet Y) (p : Space) {μ : Measure Space}
    (hf : MeasurableSet F) (hm : μ F ≠ ⊤)
    (hc : ∀ᵐ x ∂μ, x ∈ F → ∃ U ∈ labels hy p, x ∈ U) :
    μ.real F = ∑ U ∈ labels hy p, μ.real (F ∩ U) := by
  have he : F =ᵐ[μ] ⋃ U ∈ labels hy p, F ∩ U := by
    filter_upwards [hc] with x hx
    rw [Set.mem_iUnion₂]
    exact ⟨fun h => by obtain ⟨U,hu,hx'⟩ := hx h;exact ⟨U,hu,h,hx'⟩,
      by rintro ⟨_,_,h⟩;exact h.1⟩
  have hd : (labels hy p : Set (Set Space)).PairwiseDisjoint (fun U => F ∩ U) :=
    fun _ hu _ hv hn => (rooms_disjoint hy p hu hv hn).mono Set.inter_subset_right Set.inter_subset_right
  rw [measureReal_congr he,measureReal_biUnion_finset hd (fun _ hu => hf.inter (room_meas hy hu))
    (fun _ _ => measure_ne_top_of_subset Set.inter_subset_left hm)]

theorem bulk_split (hy : UnitSet Y) (hp : p ∈ Y) (hf : MeasurableSet F)
    :
    volume.real (F ∩ region Y {p}) =
      ∑ U ∈ labels hy p, volume.real ((F ∩ region Y {p}) ∩ U) := by
  have hsub : F ∩ region Y {p} ⊆ covered Y := fun _ h => h.2.1
  refine room_sum hy p (hf.inter (region_measurable hy _))
    (measure_ne_top_of_subset hsub (covered_compact Y).measure_lt_top.ne) ?_
  have hn : ∀ᵐ x : Space ∂volume, x ≠ p := by rw [ae_iff];simp
  filter_upwards [hn] with x hx h
  obtain ⟨z,hz,hh⟩ := radial_mem hy hp h.2 hx
  exact ⟨room Y z,(label_iff hy).mpr ⟨_,hz,rfl⟩,hh⟩

def patchTerm (Y : Finset Space) (p o : Space) (U F : Set Space) :=
  tau * ((surface Y).real ((F ∩ sphere p R) ∩ U) -
    (surface Y).real (sphere p R ∩ U) * atom o F)

theorem patch_sum (hy : UnitSet Y) (hf : MeasurableSet F)
    {k : Key} (hk : k.1 = {p}) :
    tau * (patchMass Y k F - patchArea Y k * atom (mark k) F) =
      ∑ U ∈ labels hy p, patchTerm Y p (mark k) U F := by
  let := covered_finite Y
  have h : ∀ᵐ x ∂surface Y, x ∈ sphere p R → ∃ U ∈ labels hy p, x ∈ U := by
    have hu := cover_surface Y (Set.Subset.refl (frontier (covered Y)))
    filter_upwards [hu] with x hx hx'
    have hh : x ∈ frontier (covered Y) := hx.mpr (Set.mem_univ _)
    have hc : x ∈ clear Y p := ⟨hx',fun _ hq => frontier_far hh hq⟩
    exact ⟨room Y x,(label_iff hy).mpr ⟨x,hc,rfl⟩,mem_connectedComponentIn (clear_free hy hc)⟩
  have he := room_sum hy p (hf.inter isClosed_sphere.measurableSet)
    (measure_ne_top (surface Y) _) (h.mono fun _ h hx => h hx.2)
  have he' := room_sum hy p isClosed_sphere.measurableSet (measure_ne_top (surface Y) _) h
  rw [patchMass,Power.patchArea,hk,skin_single,he,he',sum_mul,← sum_sub_distrib,mul_sum]
  rfl

theorem patch_zero (Y : Finset Space) (p o : Space) (U : Set Space) :
    patchTerm Y p o U Set.univ = 0 := by simp [patchTerm,atom_total]

end Liu.Fold.Chamber
