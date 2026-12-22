module

public import Packing.AnnularExtend

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## AnnularRay — Every ray from the shell center meets a supporting triangle -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

theorem first_front (hp : p ∈ interior (poly S)) (hx : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t • x+p ∈ poly S ∧ t • x+p ∉ interior (poly S) := by
  have hc : IsCompact (poly S) := S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall p
  have hr' : 0 ≤ r := by simpa using mem_closedBall.mp (hr (interior_subset hp))
  have hnx := norm_pos_iff.mpr hx
  let L := (r+1)/‖x‖
  have hl : 0 < L := by unfold L;positivity
  have hy : L • x+p ∉ interior (poly S) := by
    intro hi
    have h := mem_closedBall.mp (hr (interior_subset hi))
    rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hl.le] at h
    unfold L at h
    rw [div_mul_cancel₀ _ hnx.ne'] at h
    linarith
  obtain ⟨y,⟨a,b,_,hb,he,rfl⟩,hf⟩ :=
    Link.ArcTube.through_frontier isOpen_interior hp hy
  have hi : a • p + b • (L • x+p) ∉ interior (poly S) := by
    simpa only [interior_interior] using hf.2
  have hj := closure_minimal interior_subset hc.isClosed hf.1
  have he' : a • p + b • (L • x+p) = (b*L) • x+p := by
    rw [smul_add,smul_smul,add_comm ((b*L) • x),← add_assoc,← add_smul,he,one_smul,add_comm]
  rw [he'] at hi hj
  have hb' : 0 < b := hb.lt_of_ne fun he => by rw [← he,zero_mul,zero_smul,zero_add] at hi;exact hi hp
  exact ⟨_,mul_pos hb' hl,hj,hi⟩

theorem supported_face (hp : p ∈ interior (poly S)) (hy : y ∈ poly S)
    (hy' : y ∉ interior (poly S)) : ∃ T, Supports S p T ∧ y ∈ poly T := by
  have hc : Convex ℝ (poly S) := convex_convexHull ..
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hy'
  have hb : closure (interior (poly S)) ⊆ {a | f a ≤ f y} :=
    closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior ⟨p,hp⟩] at hb
  have he (a) (ha : a ∈ S) : f a ≤ f y := hb (subset_closure (subset_convexHull ℝ _ ha))
  let T := S.filter fun a => f a = f y
  let n := (f y-f p)⁻¹ • (InnerProductSpace.toDual ℝ Space).symm f
  have hn (a) : ⟪n,a-p⟫ = (f y-f p)⁻¹ * (f a-f p) := by
    unfold n
    rw [real_inner_smul_left,inner_sub_right];simp
  have ht := sub_pos.mpr (hf p hp)
  refine ⟨T,⟨filter_subset ..,n,?_,?_⟩,?_⟩
  · intro a ha
    rw [hn,inv_mul_le_iff₀ ht,mul_one]
    linarith [he a ha]
  · intro a ha
    rw [hn,(mem_filter.mp ha).2,inv_mul_cancel₀ ht.ne']
  obtain ⟨w,hw,ha,hb⟩ := Finset.mem_convexHull'.mp hy
  have hz : ∑ a ∈ S, w a * (f y-f a) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,ha,one_mul]
    rw [← hb,_root_.map_sum]
    simp only [map_smul,smul_eq_mul,sub_self]
  have hv (a) (ha : a ∈ S) (ht : a ∉ T) : w a = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg
      (s := S) (f := fun a => w a * (f y-f a))
      (fun a ha => mul_nonneg (hw _ ha) (sub_nonneg.mpr (he _ ha)))).mp hz a ha
    exact (mul_eq_zero.mp h).resolve_right fun h => ht (mem_filter.mpr ⟨ha,(sub_eq_zero.mp h).symm⟩)
  have hs : T ⊆ S := filter_subset ..
  exact Finset.mem_convexHull'.mpr ⟨w,fun _ h => hw _ (hs h),(sum_subset hs hv).trans ha,
    (sum_subset hs (f := fun a => w a • a) (fun a h h' => by rw [hv a h h',zero_smul])).trans hb⟩

theorem Surrounds.ray (hs : Surrounds S p) (hne : S.Nonempty) (hx : x ≠ 0) :
    ∃ T, T.card = 3 ∧ Supports S p T ∧ ∃ t : ℝ, 0 < t ∧ t • x+p ∈ poly T := by
  have hp : p ∈ interior (poly S) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (closedBall_mem_nhds p (by norm_num : (0:ℝ) < 1/2)) (hs.inside hne))
  obtain ⟨t,ht,hy,hy'⟩ := first_front hp hx
  obtain ⟨V,hh,hm⟩ := supported_face hp hy hy'
  obtain ⟨W,hw,hc,_,s,hs',w,hb⟩ := outwards hx ht hm
    (show p = (1/2:ℝ) • (p+p) by module)
  obtain ⟨hi,n,hn,hn'⟩ := hh
  have h : Supports S p W := ⟨hw.trans hi,n,hn,fun a ha => hn' _ (hw ha)⟩
  obtain ⟨T,ht,he,hT⟩ := h.triple hs hc
  exact ⟨T,he,hT,s,hs',convexHull_mono (coe_subset.mpr ht)
    (Finset.mem_convexHull'.mpr ⟨w,hb.nn,hb.mass,hb.center⟩)⟩

end Liu.Fold.Align

/-! ## AnnularNearest — Coverage of the nearest-point region by regular polyhedra along rays -/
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

theorem hull_dot (h : ∀ a ∈ T, ⟪n,a-p⟫ ≤ t) (hy : y ∈ poly T) :
    ⟪n,y-p⟫ ≤ t := by
  obtain ⟨w,hw,ha,hb⟩ := Finset.mem_convexHull'.mp hy
  have he : ∑ a ∈ T, w a • (a-p) = y-p := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,ha,hb,one_smul]
  rw [← he,inner_sum]
  have hi : ∑ a ∈ T, w a*t = t := by rw [← sum_mul,ha,one_mul]
  refine le_trans ?_ hi.le
  apply sum_le_sum
  intro a h₁
  rw [real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (h _ h₁) (hw _ h₁)

theorem nearest_scale (hc : ‖o-p‖^2 ≤ 1/2)
    (he : ∀ a ∈ T, ‖a-o‖^2 = ‖o-p‖^2)
    (hs : ∀ a ∈ T, 1 ≤ ‖a-p‖^2)
    (hm : ∀ a ∈ T, ‖x-p‖ ≤ ‖x-a‖)
    (hx : x ≠ p) (ht : 0 < t) (hy : t • (x-p)+p ∈ poly T) : 1 ≤ t := by
  have hd (a) (ha : a ∈ T) : 2*⟪o-p,a-p⟫ = ‖a-p‖^2 := by
    have h := norm_sub_sq_real (o-p) (a-p)
    rw [sub_sub_sub_cancel_right,norm_sub_rev o a,he _ ha] at h
    linarith
  have h₁ : ⟪-(o-p),t • (x-p)+p-p⟫ ≤ -(1/2) := by
    apply hull_dot _ hy
    intro a ha
    rw [inner_neg_left]
    linarith [hd a ha,hs a ha]
  have h₂ : ⟪(x-p)-(o-p),t • (x-p)+p-p⟫ ≤ 0 := by
    apply hull_dot _ hy
    intro a ha
    rw [inner_sub_left]
    have h := norm_sub_sq_real (x-p) (a-p)
    rw [sub_sub_sub_cancel_right] at h
    linarith [hd a ha,pow_le_pow_left₀ (norm_nonneg _) (hm a ha) 2]
  have h₃ := norm_sub_sq_real (o-p) (t • (x-p))
  rw [add_sub_cancel_right,inner_neg_left] at h₁
  rw [add_sub_cancel_right,inner_sub_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at h₂
  rw [norm_smul,Real.norm_of_nonneg ht.le,mul_pow] at h₃
  have he' : t * ‖x-p‖^2 ≤ t^2 * ‖x-p‖^2 := by
    linarith [sq_nonneg ‖o-p-t • (x-p)‖]
  have hp : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  nlinarith [(le_of_mul_le_mul_right he' (by positivity : 0 < ‖x-p‖^2))]

theorem RegularBlock.nearest (h : RegularBlock u D) (hu : Function.Injective u)
    (hp : p ∈ D.image u) (hs : T ⊆ D.image u)
    (hd : ∀ a ∈ T, 1 ≤ ‖a-p‖^2) (hm : ∀ a ∈ T, ‖x-p‖ ≤ ‖x-a‖)
    (ht : 0 < t) (hy : t • (x-p)+p ∈ poly T) : x ∈ patch u D := by
  have hp' : p ∈ patch u D := subset_convexHull ℝ _ hp
  by_cases hx : x = p
  · rwa [hx]
  have hr (a) (ha : a ∈ D.image u) : ‖a-centre u D‖^2 = radiusSqOf D := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact h.radius hu i hi
  have hr' : ‖centre u D-p‖^2 = radiusSqOf D := by rw [norm_sub_rev,hr p hp]
  have hl : 1 ≤ t := nearest_scale (o := centre u D)
    (by rw [hr',radiusSqOf];split <;> norm_num)
    (fun a ha => (hr a (hs ha)).trans hr'.symm) hd hm hx ht hy
  have hy' : t • (x-p)+p ∈ patch u D := convexHull_mono (coe_subset.mpr hs) hy
  have hh := (convex_convexHull ℝ (D.image u : Set Space)).add_smul_sub_mem hp' hy'
    (t := 1/t) ⟨by positivity,(div_le_one ht).mpr hl⟩
  rwa [add_sub_cancel_right,smul_smul,div_mul_cancel₀ _ ht.ne',one_smul,add_sub_cancel] at hh

end Liu.Fold.Align

/-! ## AnnularCells — Four mutually touching sites form a regular tetrahedron, leaving only the remaining supporting triangles -/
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

def MutuallyTouching (S : Finset Space) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → dist a b = 1

def FillTriples (u : Fin N → Space) :=
  ∀ p ∈ cloud u, ‖p‖ < 52 → ∀ T : Finset Space, T.card = 3 → Supports (shell (cloud u) p) p T →
    ¬ MutuallyTouching (insert p T) →
    ∃ D, RegularBlock u D ∧ D.card = 6 ∧ insert p T ⊆ D.image u

theorem indexed_subset (h : S ⊆ cloud u) :
    ∃ D : Finset (Fin N), D.image u = S := by
  refine ⟨univ.filter fun i => u i ∈ S,?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hi).2
  intro ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (h ha)
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,ha⟩)

theorem tetra_of_contacts (hu : Function.Injective u) (h : S ⊆ cloud u)
    (hc : S.card = 4) (hd : MutuallyTouching S) : ∃ D, RegularBlock u D ∧ D.image u = S := by
  obtain ⟨D,he⟩ := indexed_subset h
  have ht : D.card = 4 := by rw [← card_image_of_injective _ hu,he,hc]
  have hs (i) (hi : i ∈ D) : u i ∈ S := he ▸ mem_image_of_mem _ hi
  have he' : Clique u D := fun i hi j hj hn => hd _ (hs _ hi) _ (hs _ hj) (hu.ne hn)
  exact ⟨D,⟨⟨.inl ht,fun i hi j hj hn => .inl (he' i hi j hj hn)⟩,.inl ⟨ht,he'⟩⟩,he⟩

theorem FillTriples.block (h : FillTriples u) (hu : Function.Injective u)
    (hp : p ∈ cloud u) (hp' : ‖p‖ < 52) (hc : T.card = 3)
    (hs : Supports (shell (cloud u) p) p T) :
    ∃ D, RegularBlock u D ∧ insert p T ⊆ D.image u := by
  by_cases he : MutuallyTouching (insert p T)
  · have hn : p ∉ T := fun ht => (mem_erase.mp (mem_filter.mp (hs.1 ht)).1).1 rfl
    have hh : insert p T ⊆ cloud u :=
      insert_subset hp (fun _ ha => mem_of_mem_erase (mem_filter.mp (hs.1 ha)).1)
    obtain ⟨D,hD,hd⟩ := tetra_of_contacts hu hh (by rw [card_insert_of_notMem hn,hc]) he
    exact ⟨D,hD,hd.ge⟩
  obtain ⟨D,hD,_,hi⟩ := h _ hp hp' T hc hs he
  exact ⟨D,hD,hi⟩

theorem FillTriples.cover (h : FillTriples u) (hw : WeightedKissing) (hu : Exact r u)
    (hr : 55 ≤ r) (hc : Covered r u) : regularCover u := by
  intro x hx
  have hx' : ‖x‖ < 51 := by simpa using mem_ball.mp hx
  obtain ⟨δ,hδ,hc⟩ := hc
  obtain ⟨i,hi⟩ := hc x (by rw [mem_closedBall,dist_zero_right];linarith)
  obtain ⟨p,hp,hm⟩ := exists_min_image (cloud u) (fun a => dist x a)
    ⟨u i,mem_image_of_mem _ (mem_univ _)⟩
  have hp' : ‖p‖ < 52 := by
    have hh := hm (u i) (mem_image_of_mem _ (mem_univ _))
    rw [← dist_zero_right]
    linarith [dist_triangle_left p (0:Space) x,dist_comm x p,dist_zero_right x]
  have he := hu.tight hp (by linarith)
  have hs := surrounds hw hu.unit hp he
  have hn : (shell (cloud u) p).Nonempty := card_pos.mp (by linarith [shell_size hu.unit hp he])
  by_cases heq : x = p
  · obtain ⟨T,_,ht⟩ := Supports.triple (T := ∅) hs
      ⟨empty_subset _,0,by simp,by simp⟩ (by simp)
    obtain ⟨D,hD,hd⟩ := h.block hu.inj hp hp' ht.1 ht.2
    exact ⟨D,hD,heq.symm ▸ (show p ∈ patch u D from subset_convexHull ℝ _ (hd (mem_insert_self ..)))⟩
  obtain ⟨T,hT,ht,t,ht',hy⟩ := hs.ray hn (sub_ne_zero.mpr heq)
  obtain ⟨D,hD,hd⟩ := h.block hu.inj hp hp' hT ht
  refine ⟨D,hD,hD.nearest hu.inj (hd (mem_insert_self ..))
    (fun _ ha => hd (mem_insert_of_mem ha)) ?_ ?_ ht' hy⟩
  · intro a ha
    obtain ⟨he',ha'⟩ := mem_erase.mp (mem_filter.mp (ht.1 ha)).1
    exact hu.unit ha' hp he'
  intro a ha
  rw [← dist_eq_norm,← dist_eq_norm]
  exact hm _ (mem_of_mem_erase (mem_filter.mp (ht.1 ha)).1)

end Liu.Fold.Align

/-! ## AnnularMirror — A regular triangle and its reflection through the common center give a regular octahedron -/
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

def flipAt (o a : Space) := o+o-a

theorem flip_twice (o a : Space) : flipAt o (flipAt o a) = a := by
  unfold flipAt
  abel

theorem flip_dist (o a b : Space) : dist (flipAt o a) (flipAt o b) = dist a b := by
  rw [dist_eq_norm,dist_eq_norm,flipAt,flipAt,sub_sub_sub_cancel_left,norm_sub_rev]

theorem cross_dist (h : MutuallyTouching S) (hr : ∀ a ∈ S, ‖a-o‖^2 = 1/2)
    (ha : a ∈ S) (hb : b ∈ S) :
    dist a (flipAt o b) = if a = b then √2 else 1 := by
  have h₁ := norm_add_sq_real (a-o) (b-o)
  have h₂ := norm_sub_sq_real (a-o) (b-o)
  rw [hr _ ha,hr _ hb,show a-o+(b-o) = a-flipAt o b by unfold flipAt;abel,← dist_eq_norm] at h₁
  rw [hr _ ha,hr _ hb,sub_sub_sub_cancel_right,← dist_eq_norm] at h₂
  split
  next he =>
    rw [← sq_eq_sq₀ dist_nonneg (by positivity : 0 ≤ √(2:ℝ)),Real.sq_sqrt (by norm_num)]
    rw [he,dist_self] at h₂
    rw [he] at h₁ ⊢
    linarith
  next hn =>
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one]
    rw [h _ ha _ hb hn] at h₂
    linarith

theorem mirror_set (h : MutuallyTouching S) (hr : ∀ a ∈ S, ‖a-o‖^2 = 1/2)
    (hc : S.card = 3) :
    let V := S ∪ S.image (flipAt o)
    V.card = 6 ∧ ∀ a ∈ V, flipAt o a ∈ V ∧ dist a (flipAt o a) = √2 ∧
      ∀ b ∈ V, a ≠ b → b ≠ flipAt o a → dist a b = 1 := by
  let V := S ∪ S.image (flipAt o)
  have hf : Function.Injective (flipAt o) := Function.LeftInverse.injective (flip_twice o)
  have hd : Disjoint S (S.image (flipAt o)) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
    have he := cross_dist h hr ha hb'
    rw [dist_self] at he
    have : 0 < √(2:ℝ) := by positivity
    split at he <;> linarith
  have ht (a) (ha : a ∈ V) : flipAt o a ∈ V := by
    rcases mem_union.mp ha with ha|ha
    · exact mem_union_right _ (mem_image_of_mem _ ha)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [flip_twice]
    exact mem_union_left _ hb
  have hh (a) (ha : a ∈ S) (b) (hb : b ∈ V) (hn : a ≠ b) (he : b ≠ flipAt o a) :
      dist a b = 1 := by
    rcases mem_union.mp hb with hb|hb
    · exact h _ ha _ hb hn
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    exact (cross_dist h hr ha hc).trans (ite_eq_right (fun e => he (congrArg _ e.symm)))
  refine ⟨?_,fun a ha => ⟨ht _ ha,?_,?_⟩⟩
  · rw [card_union_of_disjoint hd,card_image_of_injective _ hf,hc]
  · rcases mem_union.mp ha with ha|ha
    · simpa using cross_dist h hr ha ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [flip_twice,dist_comm]
    simpa using cross_dist h hr hb hb
  intro b hb hn he
  rcases mem_union.mp ha with ha|ha
  · exact hh _ ha _ hb hn he
  obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
  rw [flip_twice] at he
  rw [← flip_dist o,flip_twice]
  exact hh _ hc _ (ht _ hb)
    (fun e => hn (by rw [e,flip_twice])) (hf.ne he)

end Liu.Fold.Align

/-! ## AnnularOcta — Completing an octahedron from one diagonal and two reflected sites -/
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

theorem octa_of_mirror (hu : Function.Injective u) (h : MutuallyTouching S)
    (hr : ∀ a ∈ S, ‖a-o‖^2 = 1/2) (hc : S.card = 3)
    (hs : S ⊆ cloud u) (hf : ∀ a ∈ S, flipAt o a ∈ cloud u) :
    ∃ D, RegularBlock u D ∧ D.card = 6 ∧ D.image u = S ∪ S.image (flipAt o) := by
  let V := S ∪ S.image (flipAt o)
  have hi : V ⊆ cloud u := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact hs ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact hf _ hb
  obtain ⟨D,hD⟩ := indexed_subset hi
  obtain ⟨h₁,h₂⟩ := mirror_set h hr hc
  have hd : D.card = 6 := by rw [← card_image_of_injective _ hu,hD];exact h₁
  have hmem (i) (hi : i ∈ D) : u i ∈ V := hD ▸ mem_image_of_mem _ hi
  refine ⟨D,⟨⟨.inr hd,?_⟩,.inr ⟨hd,?_⟩⟩,hd,hD⟩
  · intro i hi j hj hn
    obtain ⟨_,he,ht⟩ := h₂ _ (hmem i hi)
    by_cases hh : u j = flipAt o (u i)
    · exact .inr (by rw [hh,he])
    exact .inl (ht _ (hmem j hj) (hu.ne hn) hh)
  intro i hi
  obtain ⟨ha,he,ht⟩ := h₂ _ (hmem i hi)
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (show flipAt o (u i) ∈ D.image u by rw [hD];exact ha)
  refine ⟨j,⟨hj,by rw [hj',he]⟩,?_⟩
  rintro k ⟨hk,hk'⟩
  have hn : u i ≠ u k := by
    intro hh
    rw [hh,dist_self] at hk'
    exact (by positivity : 0 < √(2:ℝ)).ne hk'
  apply hu
  rw [hj']
  by_contra hne
  have hh := ht _ (hmem k hk) hn hne
  rw [hh] at hk'
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def MirrorPair (X : Finset Space) (p : Space) (T : Finset Space) :=
  ∃ a ∈ T, ∃ b ∈ T, ‖a-b‖^2 = 2 ∧
    MutuallyTouching ((insert p T).erase b) ∧ MutuallyTouching ((insert p T).erase a) ∧
    ∀ q ∈ (insert p T).erase b, a+b-q ∈ X

theorem MirrorPair.fill (h : MirrorPair (cloud u) p T) (hu : Function.Injective u)
    (hp : p ∈ cloud u) (hs : T ⊆ shell (cloud u) p) (hc : T.card = 3) :
    ∃ D, RegularBlock u D ∧ D.card = 6 ∧ insert p T ⊆ D.image u := by
  obtain ⟨a,ha,b,hb,hab,ht,ht',hf⟩ := h
  let S := (insert p T).erase b
  let o := (1/2:ℝ) • (a+b)
  have hn : p ∉ T := fun hh => (mem_erase.mp (mem_filter.mp (hs hh)).1).1 rfl
  have hab' : a ≠ b := by intro e;rw [e,sub_self,norm_zero] at hab;norm_num at hab
  have hm : a ∈ S := mem_erase.mpr ⟨hab',mem_insert_of_mem ha⟩
  have hmb : b ∈ insert p T := mem_insert_of_mem hb
  have hr (q) (hq : q ∈ S) : ‖q-o‖^2 = 1/2 := by
    by_cases hqa : q = a
    · rw [hqa,show a-o = (1/2:ℝ) • (a-b) by unfold o;module,norm_smul,
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_pow,hab]
      norm_num
    have h₁ := ht _ hq _ hm hqa
    have h₂ := ht' _ (mem_erase.mpr ⟨hqa,mem_of_mem_erase hq⟩) _
      (mem_erase.mpr ⟨hab'.symm,hmb⟩) (mem_erase.mp hq).1
    have he := norm_add_sq_real (q-a) (q-b)
    have he' := norm_sub_sq_real (q-a) (q-b)
    rw [← dist_eq_norm q a, h₁,← dist_eq_norm q b, h₂] at he
    rw [sub_sub_sub_cancel_left,norm_sub_rev b a,hab,← dist_eq_norm,h₁,← dist_eq_norm,h₂] at he'
    rw [show q-o = (1/2:ℝ) • (q-a+(q-b)) by unfold o;module,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_pow]
    linarith
  have hcard : S.card = 3 := by
    rw [show S = (insert p T).erase b from rfl,card_erase_of_mem hmb,card_insert_of_notMem hn,hc]
  have hin : insert p T ⊆ cloud u :=
    insert_subset hp (fun _ hq => mem_of_mem_erase (mem_filter.mp (hs hq)).1)
  have he (q) : flipAt o q = a+b-q := by unfold flipAt o;module
  obtain ⟨D,hD,hd,hv⟩ := octa_of_mirror hu ht hr hcard ((erase_subset ..).trans hin)
    (fun q hq => by rw [he];exact hf q hq)
  refine ⟨D,hD,hd,?_⟩
  rw [hv]
  intro q hq
  by_cases hh : q = b
  · exact mem_union_right _ (mem_image.mpr ⟨a,hm,by rw [he,hh];abel⟩)
  exact mem_union_left _ (mem_erase.mpr ⟨hh,hq⟩)

end Liu.Fold.Align

/-! ## AnnularCriterion — Theorem A from supporting triples on equality shells -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

def MirrorLaw (u : Fin N → Space) :=
  ∀ p ∈ cloud u, ‖p‖ < 52 → ∀ T : Finset Space, T.card = 3 →
    Supports (shell (cloud u) p) p T → ¬ MutuallyTouching (insert p T) →
      MirrorPair (cloud u) p T

def Candidates (r : ℝ) (u : Fin N → Space) :=
  Exact r u ∧ Covered r u ∧ Profiles r u ∧
    ((Twelve r u ∧ SparseEdges r u) ∨ Crowded r u)

def ShellCriterion : Prop :=
  ∃ r : ℝ, 55 ≤ r ∧ ∀ N ≤ Mesh.siteCap (r+4), ∀ u : Fin N → Space,
    Candidates r u → MirrorLaw u

theorem MirrorLaw.regular (h : MirrorLaw u) (hw : WeightedKissing) (hu : Exact r u)
    (hr : 55 ≤ r) (hc : Covered r u) : regularCover u := by
  have ht : FillTriples u := fun p hp hp' T hT hs hn =>
    (h p hp hp' T hT hs hn).fill hu.inj hp hs.1 hT
  exact ht.cover hw hu hr hc

theorem from_shells {r₀ s₀ : ℝ} (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (h : ShellCriterion) : Rim.Estimate r₀ s₀ := by
  obtain ⟨r,h₁,H⟩ := h
  refine from_profiles hw hs hr hrs ⟨r,h₁,fun N hN u hu hc hp ht => ?_⟩
  have hh : Candidates r u := ⟨hu,hc,hp,ht.imp_left fun he => ⟨he,he.sparse⟩⟩
  exact (H N hN u hh).regular hw hu h₁ hc

theorem missing_triple {r₀ s₀ : ℝ} (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (h : ¬ Rim.Estimate r₀ s₀) (R : ℝ) (hR : 55 ≤ R) :
    ∃ N ≤ Mesh.siteCap (R+4), ∃ u : Fin N → Space, Candidates R u ∧
      ∃ p ∈ cloud u, ‖p‖ < 52 ∧ ∃ T : Finset Space, T.card = 3 ∧
        Supports (shell (cloud u) p) p T ∧ ¬ MutuallyTouching (insert p T) ∧
          ¬ MirrorPair (cloud u) p T := by
  by_contra! hn
  apply h
  refine from_shells hw hs hr hrs ⟨R,hR,?_⟩
  intro N hN u hu p hp hp' T hT ht hh
  by_contra hno
  exact hno (hn N hN u hu p hp hp' T hT ht hh)

end Liu.Fold.Align

/-! ## AnnularDependence — Four coplanar obtuse vectors split into two positive dependencies -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

theorem plane_weights (hc : 3 < T.card) (h : ∀ p ∈ T, ⟪p-a,b-a⟫ = r)
    (hr : 0 < r) (o : Space) :
    ∃ w : Space → ℝ, (∑ p ∈ T, w p • (p-o)) = 0 ∧
      (∃ p ∈ T, 0 < w p) ∧ (∃ p ∈ T, w p < 0) := by
  obtain ⟨w,hw,p,hp,hp'⟩ := dependence hc a
  have hz : ∑ p ∈ T, w p = 0 := by
    have he : ⟪∑ p ∈ T, w p • (p-a),b-a⟫ = 0 := by rw [hw,inner_zero_left]
    rw [sum_inner,sum_congr rfl (show ∀ q ∈ T, ⟪w q • (q-a),b-a⟫ = w q*r from by
      intro q hq
      rw [real_inner_smul_left,h q hq]),← sum_mul] at he
    exact (mul_eq_zero.mp he).resolve_right hr.ne'
  refine ⟨w,?_,⟨p,hp,hp'⟩,?_⟩
  · simp only [smul_sub,sum_sub_distrib,← sum_smul,hz,zero_smul,sub_zero] at hw ⊢
    exact hw
  by_contra! hn
  exact hp'.ne' ((sum_eq_zero_iff_of_nonneg hn).mp hz p hp)

theorem split_weights (hw : (∑ p ∈ T, w p • (p-o)) = 0)
    (hd : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ⟪a-o,b-o⟫ ≤ 0) :
    (∑ p ∈ T.filter (fun p => 0 < w p), w p • (p-o)) = 0 := by
  let S := T.filter fun p => 0 < w p
  let U := T.filter fun p => ¬ 0 < w p
  let y := ∑ p ∈ S, w p • (p-o)
  have he : ∑ p ∈ U, w p • (p-o) = -y := by
    apply eq_neg_of_add_eq_zero_right
    exact (sum_filter_add_sum_filter_not T (fun p => 0 < w p)
      (fun p => w p • (p-o))).trans hw
  have ht : 0 ≤ ⟪y,∑ p ∈ U, w p • (p-o)⟫ := by
    rw [inner_sum]
    apply sum_nonneg
    intro b hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    rw [real_inner_smul_right]
    refine mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hb') ?_
    unfold y
    rw [sum_inner]
    apply sum_nonpos
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos ha'.le (hd _ ha _ hb (by rintro rfl;exact hb' ha'))
  rw [he,inner_neg_right,real_inner_self_eq_norm_sq] at ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖y‖] : ‖y‖^2 = 0))

theorem min_two (h : ∃ p ∈ T, 0 < w p) (hn : ∀ p ∈ T, p ≠ o)
    (hz : (∑ p ∈ T.filter (fun p => 0 < w p), w p • (p-o)) = 0) :
    2 ≤ (T.filter (fun p => 0 < w p)).card := by
  obtain ⟨p,hp,hp'⟩ := h
  let S := T.filter fun p => 0 < w p
  have hm : p ∈ S := mem_filter.mpr ⟨hp,hp'⟩
  by_contra! hc
  have he : S.card = 1 := le_antisymm (Nat.le_of_lt_succ hc) (card_pos.mpr ⟨p,hm⟩)
  have hs : S = {p} := eq_singleton_iff_unique_mem.mpr
    ⟨hm,fun a ha => card_le_one.mp he.le _ ha _ hm⟩
  change ∑ p ∈ S, w p • (p-o) = 0 at hz
  rw [hs,sum_singleton] at hz
  exact (smul_ne_zero hp'.ne' (sub_ne_zero.mpr (hn _ hp))) hz

end Liu.Fold.Align

/-! ## AnnularPairs — Partitioning four equidistant-from-center sites into two opposite pairs -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

theorem zero_pair (hc : S.card = 2) (hw : ∀ a ∈ S, 0 < w a)
    (he : ∑ a ∈ S, w a • (a-o) = 0)
    (hr : ∀ a ∈ S, ‖a-o‖^2 = r) (hp : p ∈ S) : flipAt o p ∈ S := by
  obtain ⟨a,b,hab,ha⟩ := card_eq_two.mp hc
  have h₁ : a ∈ S := ha.symm ▸ mem_insert_self ..
  have h₂ : b ∈ S := by simp [ha]
  have hz := he
  rw [ha,sum_insert (by simp [hab]),sum_singleton] at hz
  have hd := congrArg norm (eq_neg_of_add_eq_zero_left hz)
  rw [norm_neg,norm_smul,norm_smul,Real.norm_of_nonneg (hw a h₁).le,
    Real.norm_of_nonneg (hw b h₂).le,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hr a h₁).trans (hr b h₂).symm)] at hd
  have hn : b-o ≠ 0 := by
    intro hh
    have h' := (hr a h₁).trans (hr b h₂).symm
    rw [hh,norm_zero] at h'
    exact hab ((sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a-o)]))).trans
      (sub_eq_zero.mp hh).symm)
  have hx := mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) hd
  rw [hx,← smul_add] at hz
  have hv := (smul_eq_zero.mp hz).resolve_left (hw b h₂).ne'
  rw [ha] at hp
  rcases mem_insert.mp hp with hp|hp
  · rw [hp,show flipAt o a = b by unfold flipAt;linear_combination (norm := module) -hv]
    exact h₂
  rw [mem_singleton.mp hp,show flipAt o b = a by unfold flipAt;linear_combination (norm := module) -hv]
  exact h₁

theorem split_four (hc : T.card = 4) (hr : ∀ p ∈ T, ‖p-o‖^2 = r)
    (hn : ∀ p ∈ T, p ≠ o) (hd : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ⟪a-o,b-o⟫ ≤ 0)
    (hw : ∑ p ∈ T, w p • (p-o) = 0) (hp : ∃ p ∈ T, 0 < w p)
    (hq : ∃ p ∈ T, w p < 0) : ∀ p ∈ T, flipAt o p ∈ T := by
  let v := fun a => -w a
  let A := T.filter fun a => 0 < w a
  let B := T.filter fun a => 0 < v a
  have ha := split_weights hw hd
  have hv : ∑ p ∈ T, v p • (p-o) = 0 := by simp only [v,neg_smul,sum_neg_distrib,hw,neg_zero]
  have hb := split_weights hv hd
  have hA : 2 ≤ A.card := min_two hp hn ha
  have hB : 2 ≤ B.card := min_two (by simpa [v] using hq) hn hb
  have hi : A ∪ B ⊆ T := union_subset (filter_subset ..) (filter_subset ..)
  have hj : Disjoint A B := by
    refine disjoint_left.mpr fun a h₁ h₂ => ?_
    have hh := (mem_filter.mp h₂).2
    unfold v at hh
    linarith [(mem_filter.mp h₁).2]
  have ht := card_le_card hi
  rw [card_union_of_disjoint hj] at ht
  have hh := eq_of_subset_of_card_le hi (by rw [card_union_of_disjoint hj];omega)
  intro p h
  rw [← hh] at h
  rcases mem_union.mp h with h|h
  · exact (filter_subset _ _ : A ⊆ T) (zero_pair (by omega : A.card = 2)
      (fun _ hm => (mem_filter.mp hm).2) ha (fun _ hm => hr _ (mem_filter.mp hm).1) h)
  exact (filter_subset _ _ : B ⊆ T) (zero_pair (by omega : B.card = 2)
    (fun _ hm => (mem_filter.mp hm).2) hb (fun _ hm => hr _ (mem_filter.mp hm).1) h)

end Liu.Fold.Align

/-! ## AnnularSquare — Four common contacts on a long diagonal force equality and all opposite vertices -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

theorem common_plane (hq : q ∈ shared X a b) :
    ⟪q-a,b-a⟫ = ‖a-b‖^2/2 ∧ ‖q-(1/2:ℝ) • (a+b)‖^2 = 1-‖a-b‖^2/4 := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hq
  rw [norm_sub_rev] at h₁ h₂
  have h := norm_sub_sq_real (q-a) (b-a)
  rw [sub_sub_sub_cancel_right,h₁,h₂,norm_sub_rev b a] at h
  refine ⟨by linarith,?_⟩
  rw [show q-(1/2:ℝ) • (a+b) = q-a-(1/2:ℝ) • (b-a) by module,
    norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    real_inner_smul_right,norm_sub_rev b a,h₁]
  linarith

theorem shared_opposite (hx : UnitSet X) (hl : 2 ≤ ‖a-b‖^2)
    (hc : 4 ≤ (shared X a b).card) (hp : p ∈ shared X a b) :
    flipAt ((1/2:ℝ) • (a+b)) p ∈ shared X a b := by
  obtain ⟨T,ht,hs,he⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr hp) (by simp : ({p} : Finset Space).card ≤ 4) hc
  let o := (1/2:ℝ) • (a+b)
  have hr (q) (hq : q ∈ T) : ‖q-o‖^2 = 1-‖a-b‖^2/4 := (common_plane (hs hq)).2
  have hn (q) (hq : q ∈ T) : q ≠ o := by
    intro heq
    obtain ⟨z,hz,hz'⟩ := exists_mem_ne (show 1 < T.card by omega) q
    have h := (hr z hz).trans (hr q hq).symm
    rw [heq,sub_self,norm_zero] at h
    exact hz' ((sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z-o)]))).trans heq.symm)
  have hd (q) (hq : q ∈ T) (z) (hz : z ∈ T) (hne : q ≠ z) : ⟪q-o,z-o⟫ ≤ 0 := by
    have h := norm_sub_sq_real (q-o) (z-o)
    rw [sub_sub_sub_cancel_right,hr _ hq,hr _ hz] at h
    linarith [hx (mem_filter.mp (hs hq)).1 (mem_filter.mp (hs hz)).1 hne]
  obtain ⟨w,hw,h₁,h₂⟩ := plane_weights (by omega : 3 < T.card)
    (fun q hq => (common_plane (hs hq)).1) (by linarith) o
  exact hs (split_four he hr hn hd hw h₁ h₂ _ (ht (mem_singleton_self _)))

theorem shared_square (hx : UnitSet X) (hl : 2 ≤ ‖a-b‖^2)
    (hc : 4 ≤ (shared X a b).card) (hp : p ∈ shared X a b) :
    ‖a-b‖^2 = 2 ∧ ∃ q ∈ shared X a b, ∃ z ∈ shared X a b,
      q+z = a+b ∧ ‖p-q‖ = 1 ∧ ‖p-z‖ = 1 := by
  let o := (1/2:ℝ) • (a+b)
  let S := ({p,flipAt o p} : Finset Space)
  have hS : S.card ≤ 2 := by
    have h := card_insert_le p {flipAt o p}
    simpa [S] using h
  obtain ⟨q,hq,hn⟩ := not_subset.mp (show ¬ shared X a b ⊆ S from
    fun h => by have := card_le_card h;omega)
  have hn' : q ≠ p ∧ q ≠ flipAt o p := by simpa [S] using hn
  let z := flipAt o q
  have hz : z ∈ shared X a b := shared_opposite hx hl hc hq
  have hne : z ≠ p := by
    intro he
    apply hn'.2
    rw [← he]
    exact (flip_twice o q).symm
  have hd := hx (mem_filter.mp hp).1 (mem_filter.mp hq).1 hn'.1.symm
  have hd' := hx (mem_filter.mp hp).1 (mem_filter.mp hz).1 hne.symm
  have hh := norm_add_sq_real (p-o) (q-o)
  have hh' := norm_sub_sq_real (p-o) (q-o)
  have hm : ‖p-o‖^2 = 1-‖a-b‖^2/4 := (common_plane hp).2
  have hm' : ‖q-o‖^2 = 1-‖a-b‖^2/4 := (common_plane hq).2
  rw [hm,hm',show p-o+(q-o) = p-z by unfold z flipAt;abel] at hh
  rw [hm,hm',sub_sub_sub_cancel_right] at hh'
  refine ⟨by linarith,q,hq,z,hz,by unfold z flipAt o;module,?_,?_⟩
  · nlinarith [norm_nonneg (p-q)]
  nlinarith [norm_nonneg (p-z)]

end Liu.Fold.Align

/-! ## AnnularFrame — Uniqueness of the supporting normal determined by a square -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

theorem frame_dot (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hq : ‖q‖ = 1)
    (hab : ‖a-b‖^2 = 2) (haq : ‖a-q‖ = 1) (hbq : ‖b-q‖ = 1)
    (hna : ⟪n,a⟫ = 1) (hnb : ⟪n,b⟫ = 1) (hnq : ⟪n,q⟫ = 1)
    (x : Space) : ⟪n,x⟫ = ⟪a,x⟫ + ⟪b,x⟫ := by
  have h₁ : ⟪a,b⟫ = 0 := by nlinarith [norm_sub_sq_real a b]
  have h₂ : ⟪a,q⟫ = 1/2 := by nlinarith [norm_sub_sq_real a q]
  have h₃ : ⟪b,q⟫ = 1/2 := by nlinarith [norm_sub_sq_real b q]
  let z := q-(1/2:ℝ) • (a+b)
  have hz : ‖z‖^2 = 1/2 := by
    unfold z
    rw [norm_sub_sq_real,hq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      mul_pow,norm_add_sq_real,ha,hb,h₁,real_inner_smul_right,inner_add_right,
      real_inner_comm a q,real_inner_comm b q,h₂,h₃]
    norm_num
  have hz' : ‖z‖ ≠ 0 := by intro h;rw [h] at hz;norm_num at hz
  let f := ‖z‖⁻¹ • z
  have hf : ‖f‖ = 1 := by
    unfold f
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),inv_mul_cancel₀ hz']
  have h₄ : ⟪a,f⟫ = 0 := by
    unfold f z
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,inner_add_right,
      real_inner_self_eq_norm_sq,ha,h₁,h₂]
    ring
  have h₅ : ⟪b,f⟫ = 0 := by
    unfold f z
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,inner_add_right,
      real_inner_self_eq_norm_sq,hb,real_inner_comm a b,h₁,h₃]
    ring
  have h₆ : ⟪n,f⟫ = 0 := by
    unfold f z
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,inner_add_right,hna,hnb,hnq]
    ring
  let v : Fin 3 → Space := ![a,b,f]
  have ho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have h₇ : ⟪b,a⟫ = 0 := (real_inner_comm _ _).trans h₁
    have h₈ : ⟪f,a⟫ = 0 := (real_inner_comm _ _).trans h₄
    have h₉ : ⟪f,b⟫ = 0 := (real_inner_comm _ _).trans h₅
    fin_cases i <;> fin_cases j <;> simp [v,ha,hb,hf,h₁,h₄,h₅,h₇,h₈,h₉]
  have ht := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin,finrank_euclideanSpace_fin])
  have h := (OrthonormalBasis.mk ho ht.ge).sum_inner_mul_inner n x
  rw [Fin.sum_univ_three,OrthonormalBasis.coe_mk] at h
  change ⟪n,a⟫*⟪a,x⟫+⟪n,b⟫*⟪b,x⟫+⟪n,f⟫*⟪f,x⟫ = _ at h
  simpa [hna,hnb,h₆] using h.symm

end Liu.Fold.Align

/-! ## AnnularDiagonal — Recovering all contacts from a long diagonal in the same supporting plane -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

theorem square_support (hx : UnitSet X) (hp : p ∈ X)
    (ha : a ∈ T) (hb : b ∈ T) (ht : Supports (shell X p) p T)
    (hu : ∀ c ∈ T, ‖p-c‖ = 1) (hl : 2 ≤ ‖a-b‖^2) (hc : 4 ≤ (shared X a b).card) :
    ∀ c ∈ T, c ≠ a → c ≠ b → c ∈ shared X a b := by
  have he : p ∈ shared X a b := mem_filter.mpr ⟨hp,by rw [norm_sub_rev,hu a ha],
    by rw [norm_sub_rev,hu b hb]⟩
  obtain ⟨hd,q,hq,z,hz,hqz,hdq,hdz⟩ := shared_square hx hl hc he
  obtain ⟨hi,n,hn,hn'⟩ := ht
  have hS (v : Space) (hv : v ∈ shared X a b) (hh : ‖p-v‖ = 1) : ⟪n,v-p⟫ ≤ 1 := by
    have hne : v ≠ p := by rintro rfl;norm_num at hh
    exact hn _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,(mem_filter.mp hv).1⟩,by rw [hh];norm_num⟩)
  have hnq : ⟪n,q-p⟫ = 1 := by
    have he : ⟪n,q-p+(z-p)⟫ = ⟪n,a-p+(b-p)⟫ := by
      rw [show q-p+(z-p) = a-p+(b-p) by linear_combination (norm := module) hqz]
    rw [inner_add_right,inner_add_right,hn' _ ha,hn' _ hb] at he
    linarith [hS q hq hdq,hS z hz hdz]
  have hf := frame_dot (a := a-p) (b := b-p) (q := q-p)
    (by rw [norm_sub_rev,hu _ ha]) (by rw [norm_sub_rev,hu _ hb]) (by rwa [norm_sub_rev])
    (by rw [sub_sub_sub_cancel_right,hd])
    (by rw [sub_sub_sub_cancel_right];exact (mem_filter.mp hq).2.1)
    (by rw [sub_sub_sub_cancel_right];exact (mem_filter.mp hq).2.2)
    (hn' _ ha) (hn' _ hb) hnq
  intro c ht' hca hcb
  have hin (x) (hh : x ∈ T) : x ∈ X := mem_of_mem_erase (mem_filter.mp (hi hh)).1
  have hh := hf (c-p)
  rw [hn' c ht'] at hh
  have he' (x) (h : x ∈ T) : ‖x-c‖^2 = 2-2*⟪x-p,c-p⟫ := by
    have h₁ := norm_sub_sq_real (x-p) (c-p)
    rw [sub_sub_sub_cancel_right,norm_sub_rev x p,norm_sub_rev c p,hu x h,hu c ht'] at h₁
    linarith
  have hsum : ‖a-c‖^2 + ‖b-c‖^2 = 2 := by rw [he' _ ha,he' _ hb];linarith
  have h₁ := hx (hin a ha) (hin c ht') hca.symm
  have h₂ := hx (hin b hb) (hin c ht') hcb.symm
  exact mem_filter.mpr ⟨hin c ht',by nlinarith [norm_nonneg (a-c)],by nlinarith [norm_nonneg (b-c)]⟩

theorem touch_three (h : S.card = 3) (hp : p ∈ S) (ha : a ∈ S)
    (hh : ‖p-a‖ = 1) (he : ∀ c ∈ S, c ≠ p → c ≠ a → ‖p-c‖ = 1 ∧ ‖a-c‖ = 1) :
    MutuallyTouching S := by
  have hn : p ≠ a := by rintro rfl;norm_num at hh
  have ht : ((S.erase p).erase a).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hn.symm,ha⟩),card_erase_of_mem hp,h]
  have hh' (b) (hb : b ∈ S) (hbp : b ≠ p) : ‖p-b‖ = 1 := by
    by_cases hba : b = a
    · rwa [hba]
    exact (he b hb hbp hba).1
  intro x hx y hy hne
  rw [dist_eq_norm]
  by_cases hxp : x = p
  · subst x;exact hh' _ hy hne.symm
  by_cases hyp : y = p
  · subst y;rw [norm_sub_rev];exact hh' _ hx hne
  by_cases hxa : x = a
  · subst x;exact (he _ hy hyp hne.symm).2
  by_cases hya : y = a
  · subst y;rw [norm_sub_rev];exact (he _ hx hxp hne).2
  exact (hne (card_le_one.mp ht.le x (mem_erase.mpr ⟨hxa,mem_erase.mpr ⟨hxp,hx⟩⟩)
    y (mem_erase.mpr ⟨hya,mem_erase.mpr ⟨hyp,hy⟩⟩))).elim

end Liu.Fold.Align

/-! ## AnnularTest — Reduction to the common contact count of a single long edge -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

def LongPair (X T : Finset Space) :=
  ∃ a ∈ T, ∃ b ∈ T, 2 ≤ ‖a-b‖^2 ∧ 4 ≤ (shared X a b).card

theorem LongPair.mirror (h : LongPair X T) (hx : UnitSet X) (hp : p ∈ X)
    (hc : T.card = 3) (ht : Supports (shell X p) p T)
    (hu : ∀ c ∈ T, ‖p-c‖ = 1) : MirrorPair X p T := by
  obtain ⟨a,ha,b,hb,hl,hs⟩ := h
  have hne : a ≠ b := by intro e;rw [e,sub_self,norm_zero] at hl;norm_num at hl
  have hno (c) (h : c ∈ T) : p ≠ c := by
    intro he
    have hh := hu _ h
    rw [he,sub_self,norm_zero] at hh;norm_num at hh
  have hh : p ∈ shared X a b := mem_filter.mpr ⟨hp,by rw [norm_sub_rev,hu a ha],
    by rw [norm_sub_rev,hu b hb]⟩
  have hd := (shared_square hx hl hs hh).1
  have he := square_support hx hp ha hb ht hu hl hs
  have hc' (c) (h : c ∈ T) : ((insert p T).erase c).card = 3 := by
    have hn : p ∉ T := fun he => hno _ he rfl
    rw [card_erase_of_mem (mem_insert_of_mem h),card_insert_of_notMem hn,hc]
  have hm (c) (h : c ∈ T) : p ∈ (insert p T).erase c :=
    mem_erase.mpr ⟨hno c h,mem_insert_self ..⟩
  refine ⟨a,ha,b,hb,hd,?_,?_,?_⟩
  · apply touch_three (hc' b hb) (hm b hb) (mem_erase.mpr ⟨hne,mem_insert_of_mem ha⟩) (hu a ha)
    intro c h₁ h₂ h₃
    obtain ⟨hcb,hc⟩ := mem_erase.mp h₁
    have hc' := (mem_insert.mp hc).resolve_left h₂
    exact ⟨hu _ hc',(mem_filter.mp (he _ hc' h₃ hcb)).2.1⟩
  · apply touch_three (hc' a ha) (hm a ha) (mem_erase.mpr ⟨hne.symm,mem_insert_of_mem hb⟩) (hu b hb)
    intro c h₁ h₂ h₃
    obtain ⟨hca,hc⟩ := mem_erase.mp h₁
    have hc' := (mem_insert.mp hc).resolve_left h₂
    exact ⟨hu _ hc',(mem_filter.mp (he _ hc' hca h₃)).2.2⟩
  intro q hq
  obtain ⟨hqb,hq⟩ := mem_erase.mp hq
  by_cases hqa : q = a
  · rw [hqa,add_sub_cancel_left]
    exact mem_of_mem_erase (mem_filter.mp (ht.1 hb)).1
  have hq' : q ∈ shared X a b := by
    rcases mem_insert.mp hq with rfl|hq
    · exact hh
    exact he q hq hqa hqb
  rw [show a+b-q = flipAt ((1/2:ℝ) • (a+b)) q by unfold flipAt;module]
  exact (mem_filter.mp (shared_opposite hx hl hs hq')).1

def DiagonalLaw (u : Fin N → Space) :=
  ∀ p ∈ cloud u, ‖p‖ < 52 → ∀ T : Finset Space, T.card = 3 →
    Supports (shell (cloud u) p) p T → ¬ MutuallyTouching (insert p T) →
      (∀ c ∈ T, ‖p-c‖ = 1) ∧ LongPair (cloud u) T

def DiagonalCriterion : Prop :=
  ∃ r : ℝ, 55 ≤ r ∧ ∀ N ≤ Mesh.siteCap (r+4), ∀ u : Fin N → Space,
    Candidates r u → DiagonalLaw u

theorem DiagonalLaw.mirror (h : DiagonalLaw u) (hx : UnitSet (cloud u)) : MirrorLaw u := by
  intro p hp hp' T hc ht hn
  obtain ⟨hu,hl⟩ := h p hp hp' T hc ht hn
  exact hl.mirror hx hp hc ht hu

theorem from_diagonals {r₀ s₀ : ℝ} (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (h : DiagonalCriterion) : Rim.Estimate r₀ s₀ := by
  obtain ⟨r,hr',h⟩ := h
  exact from_shells hw hs hr hrs ⟨r,hr',fun N hN u hu => (h N hN u hu).mirror hu.1.unit⟩

theorem bad_diagonal {r₀ s₀ : ℝ} (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (h : ¬ Rim.Estimate r₀ s₀) (R : ℝ) (hR : 55 ≤ R) :
    ∃ N ≤ Mesh.siteCap (R+4), ∃ u : Fin N → Space, Candidates R u ∧
      ∃ p ∈ cloud u, ‖p‖ < 52 ∧ ∃ T : Finset Space, T.card = 3 ∧
        Supports (shell (cloud u) p) p T ∧ ¬ MutuallyTouching (insert p T) ∧
          ((∃ c ∈ T, 1 < ‖p-c‖ ∧ BlockedPoint (cloud u) p c) ∨
           ((∀ c ∈ T, ‖p-c‖ = 1) ∧ ¬ LongPair (cloud u) T)) := by
  obtain ⟨N,hN,u,hu,p,hp,hp',T,hT,ht,hn,he⟩ := missing_triple hw hs hr hrs h R hR
  refine ⟨N,hN,u,hu,p,hp,hp',T,hT,ht,hn,?_⟩
  by_cases hc : ∀ c ∈ T, ‖p-c‖ = 1
  · exact .inr ⟨hc,fun hl => he (hl.mirror hu.1.unit hp hT ht hc)⟩
  push Not at hc
  obtain ⟨c,hc,hh⟩ := hc
  have hl := lt_of_le_of_ne (shell_sep hu.1.unit hp (ht.1 hc)) (Ne.symm hh)
  have hh' := hu.2.2.1 p hp (by linarith)
  refine .inl ⟨c,hc,hl,?_⟩
  rcases hh'.2 with ha|ha
  · exact (hh (ha.2 c (ht.1 hc))).elim
  exact ha.2.2 c (ht.1 hc) hl

end Liu.Fold.Align
