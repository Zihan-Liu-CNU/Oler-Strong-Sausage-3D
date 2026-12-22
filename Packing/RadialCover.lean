module

public import Packing.RadialStar
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## RadialPin — Propagation along walls and supporting sites excludes interior walls -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber

def Lined (Y V : Finset Space) :=
  ∀ x ∈ frontier (hull V), ∃ S ⊆ V, Wall Y S ∧ x ∈ hull S

theorem wall_weight (hy : UnitSet Y) (h : Wall Y S) (hx : Blend S w x)
    (ht : Wall Y T) (hm : x ∈ hull T) (hp : p ∈ S) (hw : 0 < w p) : p ∈ T := by
  obtain ⟨z,d,he,_⟩ := h.strict hy
  let u := fun a => if a ∈ S then w a else 0
  have hu (a) (ha : a ∈ S) : u a = w a := ite_eq_left ha
  have hs : ∑ a ∈ Y, u a = 1 := by
    rw [← sum_subset h.1 (f := u) (fun a _ hn => ite_eq_right hn),sum_congr rfl hu,hx.mass]
  have hh : Weights Y x z u := by
    refine ⟨?_,hs.le,fun hn => (hn hs).elim,?_,?_⟩
    · intro a _
      unfold u
      split
      · exact hx.nn a ‹_›
      exact le_rfl
    · intro a _ hn
      exact (he.on a (by_contra fun h' => hn (ite_eq_right h'))).trans (he.radius _).symm
    have ht' : ∑ a ∈ Y, u a • a = x := by
      rw [← sum_subset h.1 (f := fun a => u a • a)
        (fun a _ hn => by simp [u,hn]),sum_congr rfl (fun a ha => by rw [hu a ha] :
          ∀ a ∈ S, u a • a = w a • a),hx.center]
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hs,ht',one_smul]
  exact (ht.pin hy hm hh).2 (mem_filter.mpr ⟨h.1 hp,(hu _ hp).symm ▸ hw⟩)

theorem blend_move (hx : Blend S w x) (hp : p ∈ S) (ht : 0 < t) (hl : t ≤ 1) :
    ∃ v, Blend S v (t • (p-x)+x) ∧ 0 < v p := by
  let v := fun y => (if y = p then t else 0) + (1-t)*w y
  have ha : 0 ≤ 1-t := sub_nonneg.mpr hl
  refine ⟨v,⟨?_,?_,?_⟩,?_⟩
  · intro y hy
    exact add_nonneg (by split <;> linarith) (mul_nonneg ha (hx.nn y hy))
  · simp only [v,sum_add_distrib,sum_ite_eq',ite_eq_left hp,← mul_sum,hx.mass];ring
  · simp only [v,add_smul,ite_smul,zero_smul,mul_smul,sum_add_distrib,sum_ite_eq',
      ite_eq_left hp,← smul_sum,hx.center]
    module
  simpa only [v,ite_eq_left (show p = p from rfl),ite_true] using add_pos_of_pos_of_nonneg ht (mul_nonneg ha (hx.nn p hp))

theorem Lined.inside (h : Lined Y V) (hy : UnitSet Y) (D : Model V) (hsub : V ⊆ Y) (hs : Wall Y S)
    (hx : x ∈ hull S) (hi : x ∈ interior (hull V)) : S ⊆ V := by
  obtain ⟨w,hw,ha,hb⟩ := Finset.mem_convexHull'.mp hx
  intro p hp
  by_contra hn
  let f := fun t : ℝ => t • (p-x)+x
  have hc : Continuous f := by unfold f;fun_prop
  have he : f '' Set.Icc 0 1 ⊆ interior (hull V) ∪ (hull V)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases hm : f t ∈ hull V
    · left
      by_contra hne
      obtain ⟨T,ht',hW,hT⟩ := h _ ⟨subset_closure hm,hne⟩
      rcases ht.1.eq_or_lt with he|he
      · exact hne (by simpa [f,← he] using hi)
      obtain ⟨v,hv,hv'⟩ := blend_move (show Blend S w x from ⟨hw,ha,hb⟩) hp he ht.2
      exact hn (ht' (wall_weight hy hs hv hW hT hp hv'))
    exact .inr hm
  have hh : IsPreconnected (f '' Set.Icc 0 1) := isPreconnected_Icc.image _ hc.continuousOn
  have hv : IsClosed (hull V) := V.finite_toSet.isClosed_convexHull ℝ
  rcases hh.subset_or_subset isOpen_interior hv.isOpen_compl
      (Set.disjoint_left.mpr fun _ hu h' => h' (interior_subset hu)) he with hh|hh
  · have ha := hh (show p ∈ f '' Set.Icc 0 1 from ⟨1,⟨zero_le_one,le_rfl⟩,by simp [f]⟩)
    exact hn (D.no_extra hy hsub (hs.1 hp) (interior_subset ha))
  exact hh (show x ∈ f '' Set.Icc 0 1 from ⟨0,⟨le_rfl,zero_le_one⟩,by simp [f]⟩) (interior_subset hi)

end Liu.Fold.Align

/-! ## RadialFront — Stability of supporting hyperplanes and interior hull points under vertex perturbation -/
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

theorem front_selection (hh : (interior (patch u D)).Nonempty)
    (hx : x ∈ frontier (patch u D)) :
    ∃ E ⊆ D, E.Nonempty ∧ x ∈ patch u E ∧
      ∀ p ∈ patch u E, p ∉ interior (patch u D) := by
  have hc : Convex ℝ (patch u D) := convex_convexHull ..
  have hd : IsClosed (patch u D) := (D.image u).finite_toSet.isClosed_convexHull ℝ
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hx.2
  have hb : closure (interior (patch u D)) ⊆ {a | f a ≤ f x} :=
    closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hh,hd.closure_eq] at hb
  let n := (InnerProductSpace.toDual ℝ Space).symm f
  have h (a) : ⟪n,a-x⟫ = f a - f x := by rw [inner_sub_right];simp [n]
  have hx' : x ∈ patch u D := hd.closure_eq ▸ hx.1
  obtain ⟨E,hE,he,hm,hl⟩ := select_face (n := n) hx'
    (fun p hp => by rw [h];exact sub_nonpos.mpr (hb hp))
  refine ⟨E,hE,he,hm,?_⟩
  intro p hp hi
  exact (sub_neg.mpr (hf p hi)).ne ((h p).symm.trans (hl _ hp))

theorem inner_transfer (hx : x ∈ interior (patch u D)) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Fin N → Space, dist v u < r →
      closedBall x r ⊆ patch v D := by
  obtain ⟨t,ht,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨t/2,by positivity,?_⟩
  intro v hv
  have h' : closedBall x (2*(t/2)) ⊆ patch u D := by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply ball_stays h' (by positivity)
  intro p hp
  obtain ⟨q,hq,hd⟩ := patch_near u v D p hp
  exact ⟨q,hq,hd.trans (by rw [dist_comm];exact hv.le)⟩

def Touch (u : Fin N → Space) (D E : Finset (Fin N)) :=
  ∃ p ∈ patch u E, p ∈ interior (patch u D)

theorem Touch.nearby (h : Touch u D E) : ∀ᶠ v in 𝓝 u, Touch v D E := by
  obtain ⟨p,hp,hi⟩ := h
  obtain ⟨t,ht,h⟩ := inner_transfer hi
  filter_upwards [Metric.ball_mem_nhds u ht] with v hv
  obtain ⟨q,hq,hd⟩ := patch_near u v E p hp
  refine ⟨q,hq,interior_maximal (ball_subset_closedBall.trans (h v hv)) isOpen_ball ?_⟩
  rw [mem_ball,dist_comm]
  exact hd.trans_lt (by rw [dist_comm];exact mem_ball.mp hv)

theorem has_interior (h : (interior (patch u D)).Nonempty) :
    ∀ᶠ v in 𝓝 u, (interior (patch v D)).Nonempty := by
  obtain ⟨x,hx⟩ := h
  have hh : Touch u D D := ⟨_,interior_subset hx,hx⟩
  filter_upwards [hh.nearby] with v hv
  obtain ⟨p,_,hp⟩ := hv
  exact ⟨p,hp⟩

end Liu.Fold.Align

/-! ## RadialNormal — Stability of strict one-sidedness at triangular faces -/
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

def oneSide (u : Fin N → Space) (D E : Finset (Fin N)) :=
  ∃ i ∈ E, ∃ n : Space, (∀ j ∈ E, ⟪n,u j-u i⟫ = 0) ∧
    ∀ j ∈ D, j ∉ E → ⟪n,u j-u i⟫ < 0

def ortho (a b n : Space) :=
  (⟪a,a⟫*⟪b,b⟫ - ⟪a,b⟫^2) • n -
    (⟪n,a⟫*⟪b,b⟫ - ⟪n,b⟫*⟪a,b⟫) • a -
    (⟪n,b⟫*⟪a,a⟫ - ⟪n,a⟫*⟪a,b⟫) • b

theorem ortho_pair (a b n : Space) : ⟪ortho a b n,a⟫ = 0 ∧ ⟪ortho a b n,b⟫ = 0 := by
  simp only [ortho,inner_sub_left,real_inner_smul_left,real_inner_comm b a]
  constructor <;> ring

def Equilateral (u : Fin N → Space) (E : Finset (Fin N)) :=
  E.card = 3 ∧ ∀ i ∈ E, ∀ j ∈ E, i ≠ j → dist (u i) (u j) = 1

theorem oneSide.nearby (h : oneSide u D E) (he : Equilateral u E) :
    ∀ᶠ v in 𝓝 u, oneSide v D E := by
  obtain ⟨i,hi,n,hn,hl⟩ := h
  have h₂ : (E.erase i).card = 2 := by rw [card_erase_of_mem hi,he.1]
  obtain ⟨j,k,hjk,hjk'⟩ := card_eq_two.mp h₂
  obtain ⟨hji,hj⟩ := mem_erase.mp (show j ∈ E.erase i by simp [hjk'])
  obtain ⟨hki,hk⟩ := mem_erase.mp (show k ∈ E.erase i by simp [hjk'])
  let a := fun v : Fin N → Space => v j-v i
  let b := fun v : Fin N → Space => v k-v i
  let f := fun v => ortho (a v) (b v) n
  have ha : ‖a u‖ = 1 := (dist_eq_norm ..).symm.trans (he.2 j hj i hi hji)
  have hb : ‖b u‖ = 1 := (dist_eq_norm ..).symm.trans (he.2 k hk i hi hki)
  have hab : ‖a u-b u‖ = 1 := by
    unfold a b
    rw [sub_sub_sub_cancel_right,← dist_eq_norm,he.2 j hj k hk hjk]
  have hc : ⟪a u,b u⟫ = 1/2 := by
    have hh := norm_sub_sq_real (a u) (b u)
    rw [ha,hb,hab] at hh
    linarith
  have hfu : f u = (3/4:ℝ) • n := by
    have h₁ : ⟪n,a u⟫ = 0 := hn j hj
    have h₂ : ⟪n,b u⟫ = 0 := hn k hk
    unfold f ortho
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h₁,h₂,hc,ha,hb]
    norm_num
  have hu : ∀ᶠ v in 𝓝 u, ∀ l ∈ D, l ∉ E → ⟪f v,v l-v i⟫ < 0 := by
    apply (eventually_all_finset D).mpr
    intro l hl'
    by_cases he' : l ∈ E
    · exact Eventually.of_forall fun _ h => (h he').elim
    have h₁ : Continuous (fun v => ⟪f v,v l-v i⟫) := by unfold f ortho a b;fun_prop
    have h₂ : ⟪f u,u l-u i⟫ < 0 := by rw [hfu,real_inner_smul_left];linarith [hl l hl' he']
    exact (h₁.continuousAt.eventually (gt_mem_nhds h₂)).mono fun _ h _ => h
  filter_upwards [hu] with v hv
  refine ⟨i,hi,f v,?_,hv⟩
  intro l hl'
  by_cases hli : l = i
  · rw [hli,sub_self,inner_zero_right]
  have hh := mem_erase.mpr ⟨hli,hl'⟩
  rw [hjk',mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl
  · exact (ortho_pair ..).1
  exact (ortho_pair ..).2

end Liu.Fold.Align

/-! ## RadialSide — Excluding interior triangular walls and identifying perturbed walls -/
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

theorem support_le (h : ∀ i ∈ D, ⟪n,u i⟫ ≤ t) (hx : x ∈ patch u D) : ⟪n,x⟫ ≤ t := by
  obtain ⟨w,hw,h₁,h₂⟩ := Finset.mem_convexHull'.mp hx
  rw [← h₂,inner_sum]
  have he : t = ∑ y ∈ D.image u, w y * t := by rw [← sum_mul,h₁,one_mul]
  refine le_trans ?_ he.ge
  apply sum_le_sum
  intro y hy
  rw [real_inner_smul_right]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact mul_le_mul_of_nonneg_left (h _ hi) (hw _ hy)

theorem oneSide.outside (h : oneSide u D E) (hc : E.card < D.card)
    (hx : x ∈ patch u E) (hi : x ∈ interior (patch u D)) : False := by
  obtain ⟨i,_,n,hn,hl⟩ := h
  have hm : ∀ j ∈ D, ⟪n,u j⟫ ≤ ⟪n,u i⟫ := by
    intro j hj
    rw [← sub_nonpos,← inner_sub_right]
    by_cases he : j ∈ E
    · exact (hn j he).le
    exact (hl j hj he).le
  obtain ⟨j,hj,he⟩ := exists_mem_notMem_of_card_lt_card hc
  have hlt := hl j hj he
  rw [inner_sub_right] at hlt
  have hh : ⟪n,x-u i⟫ = 0 := level_hull hn x hx
  obtain ⟨y,hy,t,ht,ht',hy'⟩ := extend_interior hi (u j)
  have hb := support_le hm hy
  rw [inner_sub_right,hy',inner_add_right,real_inner_smul_right,real_inner_smul_right] at hh
  nlinarith only [hh,mul_neg_of_pos_of_neg ht hlt,mul_le_mul_of_nonneg_left hb
    (sub_nonneg.mpr ht'.le)]

def MetricCell (u : Fin N → Space) (D : Finset (Fin N)) : Prop :=
  (D.card = 4 ∨ D.card = 6) ∧
    ∀ i ∈ D, ∀ j ∈ D, i ≠ j → dist (u i) (u j) = 1 ∨ dist (u i) (u j) = √2

theorem triangle_test (h : MetricCell u D) (hs : E ⊆ D)
    (hv : Function.Injective u') (hd : dist u' u < 0.0005) :
    Wall (cloud u') (E.image u') ↔ Equilateral u E := by
  have ha (i j) : dist (u i) (u j) ≤ dist (u' i) (u' j) + 0.001 := by
    linarith [dist_triangle4 (u i) (u' i) (u' j) (u j),dist_le_pi_dist u' u i,
      dist_le_pi_dist u' u j,dist_comm (u i) (u' i)]
  constructor
  · rintro ⟨_,hc,hh⟩
    rw [card_image_of_injective _ hv] at hc
    refine ⟨hc,fun i hi j hj hn => ?_⟩
    rcases h.2 i (hs hi) j (hs hj) hn with he|he
    · exact he
    have hl := hh _ (mem_image_of_mem u' hi) _ (mem_image_of_mem u' hj) (hv.ne hn)
    rw [← dist_eq_norm] at hl
    have ht : (1.4:ℝ) ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)];norm_num
    linarith [ha i j]
  rintro ⟨hc,hh⟩
  refine ⟨image_mono _ (subset_univ _),by rwa [card_image_of_injective _ hv],?_⟩
  intro p hp q hq hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  rw [← dist_eq_norm]
  linarith [hh i hi j hj (fun he => hn (congrArg u' he)),dist_triangle4 (u' i) (u i) (u j) (u' j),
    dist_le_pi_dist u' u i,dist_le_pi_dist u' u j,dist_comm (u j) (u' j)]

end Liu.Fold.Align

/-! ## RadialCell — Stability of model chambers under finite geometric conditions -/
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

structure CellTest (u : Fin N → Space) (D : Finset (Fin N)) : Prop where
  model : MetricCell u D
  inside : (interior (patch u D)).Nonempty
  faces : ∀ E ⊆ D, E.Nonempty → Touch u D E ∨
    ∃ G ⊆ D, E ⊆ G ∧ Equilateral u G
  sided : ∀ E ⊆ D, Equilateral u E → oneSide u D E

theorem MetricCell.approx (h : MetricCell u D) (hi : Function.Injective u)
    (hv : Function.Injective u') (hd : dist u' u < 0.0005) : Nonempty (Model (D.image u')) := by
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair u' u hv hi
  refine ⟨⟨by rw [card_image_of_injective _ hv];exact h.1,f,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [hf]
    linarith [dist_le_pi_dist u' u i]
  intro x hx y hy hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [hf,hf]
  exact h.2 i hi j hj (fun he => hn (congrArg u' he))

theorem CellTest.nearby (h : CellTest u D) (hi : Function.Injective u) :
    ∀ᶠ v in 𝓝 u, Function.Injective v → UnitSet (cloud v) →
      D.image v ∈ modelRooms (cloud v) ∧ Lined (cloud v) (D.image v) := by
  have h₁ : ∀ᶠ v in 𝓝 u, ∀ E : Finset (Fin N), Touch u D E → Touch v D E := by
    apply eventually_all.mpr
    intro E
    by_cases he : Touch u D E
    · exact he.nearby.mono fun _ hv _ => hv
    exact Eventually.of_forall fun _ hh => (he hh).elim
  have h₂ : ∀ᶠ v in 𝓝 u, ∀ E ⊆ D, Equilateral u E → oneSide v D E := by
    apply eventually_all.mpr
    intro E
    by_cases he : E ⊆ D ∧ Equilateral u E
    · exact ((h.sided E he.1 he.2).nearby he.2).mono fun _ hv _ _ => hv
    exact Eventually.of_forall fun _ hs hh => (he ⟨hs,hh⟩).elim
  filter_upwards [h₁,h₂,has_interior h.inside,Metric.ball_mem_nhds u
    (show (0:ℝ) < 0.0005 by norm_num)] with v htouch hside hinter hdist
  intro hv hy
  have hd := mem_ball.mp hdist
  obtain ⟨M⟩ := h.model.approx hi hv hd
  have hs : D.image v ⊆ cloud v := image_mono _ (subset_univ _)
  have hw : Lined (cloud v) (D.image v) := by
    intro x hx
    obtain ⟨E,he,hn,hx',ha⟩ := front_selection hinter hx
    rcases h.faces E he hn with ht|⟨G,hg,hg',hh⟩
    · obtain ⟨p,hp,hp'⟩ := htouch E ht
      exact (ha p hp hp').elim
    exact ⟨_,image_mono v hg,(triangle_test h.model hg hv hd).mpr hh,patch_mono hg' hx'⟩
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr hs,⟨M⟩,?_,hinter,?_⟩,hw⟩
  · intro x hx
    obtain ⟨S,_,hh,hm⟩ := hw x hx
    exact ⟨S,hh,hm⟩
  intro x hx
  apply free_iff.mpr
  intro S hS hm
  have hsub := hw.inside hy M hs hS hm hx
  let E := D.filter fun i => v i ∈ S
  have he : E ⊆ D := filter_subset ..
  have hi' : E.image v = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hsub hp)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hp⟩)
  rw [← hi'] at hS hm
  have hh := (triangle_test h.model he hv hd).mp hS
  apply (hside E he hh).outside _ hm hx
  rw [hh.1]
  rcases h.model.1 with h|h <;> omega

end Liu.Fold.Align

/-! ## RadialStatic — Tilings within radius fifty imply the required neighborhood coverage -/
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

theorem uniform_blend (hs : S ⊆ T) (hn : S.Nonempty) :
    ∃ c ∈ poly S, ∃ w, Blend T w c ∧ ∀ p ∈ S, 0 < w p := by
  have hpos : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  let w := fun p => if p ∈ S then (S.card:ℝ)⁻¹ else 0
  let c := ∑ p ∈ S, w p • p
  have hw (p) (_ : p ∈ T) : 0 ≤ w p := by unfold w;split <;> positivity
  have hm : ∑ p ∈ S, w p = 1 := by
    rw [sum_congr rfl (show ∀ p ∈ S, w p = (S.card:ℝ)⁻¹ from fun _ hp => ite_eq_left hp),
      sum_const,nsmul_eq_mul,mul_inv_cancel₀ hpos.ne']
  refine ⟨c,Finset.mem_convexHull'.mpr ⟨w,fun _ hp => hw _ (hs hp),hm,rfl⟩,w,
    ⟨hw,?_,?_⟩,fun p hp => ?_⟩
  · rw [← sum_subset hs (f := w) (fun _ _ hp => ite_eq_right hp),hm]
  · exact (sum_subset hs (f := fun p => w p • p) (fun _ _ hp => by simp [w,hp])).symm
  unfold w
  rw [ite_eq_left hp]
  exact inv_pos.mpr hpos

def StaticCover (u : Fin N → Space) (A₀ : Finset (Finset (Fin N))) :=
  (∀ D ∈ A₀, CellTest u D) ∧ closedBall (0:Space) 50 ⊆ tiles u A₀

theorem StaticCover.star (h : StaticCover u A₀) (hi : Function.Injective u)
    (hy : UnitSet (cloud u)) (hD : D ∈ A₀) (he : E ⊆ D)
    (hen : E.Nonempty) (hne : ∃ i ∈ E, ‖u i‖ ≤ 47) : Star u A₀ E := by
  have hm (D) (hd : D ∈ A₀) := (h.1 D hd).nearby hi |>.self_of_nhds
  rcases (h.1 D hD).faces E he hen with ht|⟨G,hg,hg',hh⟩
  · obtain ⟨c,hc,hc'⟩ := ht
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc')
    exact ⟨c,hc,r,hr,fun _ hp => ⟨D,hD,he,hb hp⟩⟩
  obtain ⟨c,hc,w,hw,hw'⟩ := uniform_blend (image_mono u hg') (hen.image u)
  have hwall := (triangle_test (h.1 D hD).model hg hi
    (by rw [dist_self];norm_num)).mpr hh
  have hall (T) (hT : T ∈ A₀) (hct : c ∈ patch u T) : E ⊆ T := by
    obtain ⟨hv,hl⟩ := hm T hT hi hy
    have hfront : c ∈ frontier (hull (T.image u)) := by
      refine ⟨subset_closure hct,fun hint => ?_⟩
      exact free_iff.mp ((room_data hv).2.2.2.2 hint) _ hwall (patch_mono hg' hc)
    obtain ⟨S,hs,hs',hc'⟩ := hl c hfront
    apply (image_subset_image_iff hi).mp
    intro p hp
    exact hs (wall_weight hy hwall hw hs' hc' (image_mono u hg' hp) (hw' p hp))
  have hsmall : c ∈ ball (0:Space) 50 := by
    obtain ⟨i,hi',hi''⟩ := hne
    have hb := poly_radius (narrow_room (hm D hD hi hy).1) (patch_mono he hc)
      (subset_convexHull ℝ _ (mem_image_of_mem u (he hi')))
    rw [mem_ball,dist_zero_right]
    linarith [norm_sub_le c (u i),norm_le_norm_sub_add c (u i)]
  have hevent : ∀ᶠ p in 𝓝 c, ∀ T ∈ A₀, p ∈ patch u T → E ⊆ T := by
    apply (eventually_all_finset A₀).mpr
    intro T ht
    by_cases hn : c ∈ patch u T
    · exact Eventually.of_forall fun _ _ => hall T ht hn
    have hclosed : IsClosed (patch u T) := (T.image u).finite_toSet.isClosed_convexHull ℝ
    filter_upwards [hclosed.isOpen_compl.mem_nhds hn] with p hp hp'
    exact (hp hp').elim
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hsmall) hevent)
  refine ⟨c,hc,r,hr,?_⟩
  intro p hp
  obtain ⟨hp',hh'⟩ := hb hp
  obtain ⟨T,ht,hpT⟩ := Set.mem_iUnion₂.mp (h.2 (ball_subset_closedBall hp'))
  exact ⟨T,ht,hh' T ht hpT,hpT⟩

end Liu.Fold.Align

/-! ## RadialCriterion — Theorem A from local tilings of unperturbed finite equality configurations -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

theorem StaticCover.tilings (h : StaticCover u A₀) (hi : Function.Injective u)
    (hy : UnitSet (cloud u)) : Tilings u := by
  have hc : Charted u A₀ := ⟨(closedBall_subset_closedBall (by norm_num :
    (43:ℝ) ≤ 50)).trans h.2,fun _ hD _ hs hn => h.star hi hy hD hs hn⟩
  have hh : ∀ᶠ v in 𝓝 u, Function.Injective v → UnitSet (cloud v) →
      Tiled (cloud v) 0 (houses A₀ v) := by
    have hr := (eventually_all_finset A₀).mpr (fun D hd => (h.1 D hd).nearby hi)
    filter_upwards [hc.preserves,hr] with v hv hm hinj hx
    apply hv
    intro V hV
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hV
    exact (hm D hD hinj hx).1
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨A₀,δ/2,by positivity,?_⟩
  intro v hv hx hnear
  have he := (dist_pi_le_iff (by positivity : 0 ≤ δ/2)).mpr (fun i => (hnear i).le)
  exact hd (he.trans_lt (by linarith)) hv hx

def StaticCriterion : Prop :=
  ∃ r : ℝ, 55 ≤ r ∧ ∀ N ≤ Mesh.siteCap (r+4), ∀ u : Fin N → Space,
    Exact r u → Covered r u → (Twelve r u ∨ Crowded r u) → ∃ A₀, StaticCover u A₀

theorem from_static {r₀ s₀ : ℝ} (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (h : StaticCriterion) : Rim.Estimate r₀ s₀ := by
  obtain ⟨r,h₁,H⟩ := h
  refine from_tilings hw hs hr hrs ⟨r,h₁,?_⟩
  intro N hN u hu hc ht
  obtain ⟨A₀,ha⟩ := H N hN u hu hc ht
  exact ha.tilings hu.inj hu.unit

end Liu.Fold.Align

/-! ## RadialRegular — Regular tetrahedra and octahedra from edge lengths and their barycentric radii -/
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

def Clique (u : Fin N → Space) (D : Finset (Fin N)) :=
  ∀ i ∈ D, ∀ j ∈ D, i ≠ j → dist (u i) (u j) = 1

def RegularBlock (u : Fin N → Space) (D : Finset (Fin N)) :=
  MetricCell u D ∧ ((D.card = 4 ∧ Clique u D) ∨
    D.card = 6 ∧ ∀ i ∈ D, ∃! j, j ∈ D ∧ dist (u i) (u j) = √2)

def radiusSqOf {N : ℕ} (D : Finset (Fin N)) : ℝ := if D.card = 4 then 3/8 else 1/2

theorem RegularBlock.row (h : RegularBlock u D) (i) (hi : i ∈ D) :
    ∑ j ∈ D, ‖u j-u i‖^2 = (D.card:ℝ) * (2*radiusSqOf D) := by
  have ht : √(2:ℝ) ≠ 0 := by positivity
  rcases h.2 with ⟨hc,he⟩|⟨hc,he⟩
  · have ha (j) (hj : j ∈ D) : ‖u j-u i‖^2 = (1:ℝ) - (if j = i then 1 else 0) := by
      by_cases hn : j = i
      · simp [hn]
      rw [← dist_eq_norm,he j hj i hi hn,ite_eq_right hn];norm_num
    rw [sum_congr rfl ha,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',ite_eq_left hi]
    norm_num [radiusSqOf,hc]
  obtain ⟨k,⟨hk,hk'⟩,hu⟩ := he i hi
  have hn : i ≠ k := by rintro rfl;rw [dist_self] at hk';exact ht hk'.symm
  have ha (j) (hj : j ∈ D) :
      ‖u j-u i‖^2 = (1:ℝ) - (if j = i then 1 else 0) + (if j = k then 1 else 0) := by
    rw [← dist_eq_norm,dist_comm]
    by_cases hh : j = i
    · simp [hh,hn]
    rw [ite_eq_right hh]
    by_cases hh' : j = k
    · rw [ite_eq_left hh',hh',hk',Real.sq_sqrt (by norm_num)];norm_num
    rw [ite_eq_right hh']
    rcases h.1.2 i hi j hj (Ne.symm hh) with he'|he'
    · rw [he'];norm_num
    exact (hh' (hu _ ⟨hj,he'⟩)).elim
  rw [sum_congr rfl ha,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',
    sum_ite_eq',ite_eq_left hi,ite_eq_left hk]
  norm_num [radiusSqOf,hc]

def centre (u : Fin N → Space) (D : Finset (Fin N)) := avg (D.image u)

theorem avg_blend (hn : S.Nonempty) :
    Blend S (fun _ => (S.card : ℝ)⁻¹) (avg S) := by
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  refine ⟨fun _ _ => by positivity,?_,?_⟩
  · rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc.ne']
  rw [← smul_sum,avg]

theorem RegularBlock.nonempty (h : RegularBlock u D) : D.Nonempty :=
  card_pos.mp (by rcases h.1.1 with he|he <;> omega)

theorem RegularBlock.radius (h : RegularBlock u D) (hu : Function.Injective u)
    (i) (hi : i ∈ D) : ‖u i-centre u D‖^2 = radiusSqOf D := by
  let S := D.image u
  let w := fun _ : Space => (S.card:ℝ)⁻¹
  let c := centre u D
  have hc : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr h.nonempty
  have hb : Blend S w c := avg_blend (h.nonempty.image u)
  have hr (j) (hj : j ∈ D) : ‖u j-c‖^2 = 2*radiusSqOf D - spread S w c := by
    have he := hb.shift (u j)
    have hf : spread S w (u j) = 2*radiusSqOf D := by
      unfold spread S w
      rw [← mul_sum,card_image_of_injective _ hu,sum_image hu.injOn,h.row j hj,
        inv_mul_cancel_left₀ hc.ne']
    rw [hf,norm_sub_rev c] at he
    linarith
  have he : spread S w c = 2*radiusSqOf D - spread S w c := by
    calc
      spread S w c = ∑ y ∈ S, w y * (2*radiusSqOf D - spread S w c) := by
        apply sum_congr rfl
        intro y hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        rw [hr j hj]
      _ = _ := by rw [← sum_mul,hb.mass,one_mul]
  change ‖u i-c‖^2 = _
  linarith [hr i hi]

end Liu.Fold.Align

/-! ## RadialCentre — Interior barycenters, antipodal midpoints and one-sided triangular faces -/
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

theorem avg_inside (hn : V.Nonempty) (hi : (interior (poly V)).Nonempty) :
    avg V ∈ interior (poly V) := by
  by_contra hh
  have hc : Convex ℝ (poly V) := convex_convexHull ..
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hh
  have h : closure (interior (poly V)) ⊆ {a | f a ≤ f (avg V)} :=
    closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi] at h
  have hm : ∑ p ∈ V, (f (avg V)-f p) = 0 := by
    have hc : 0 < (V.card:ℝ) := by exact_mod_cast card_pos.mpr hn
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,avg,map_smul,smul_eq_mul,mul_inv_cancel_left₀ hc.ne',
      _root_.map_sum,sub_self]
  have ha := (sum_eq_zero_iff_of_nonneg (s := V) (f := fun p => f (avg V)-f p)
    (fun p hp => sub_nonneg.mpr (h (subset_closure (subset_convexHull ℝ _ hp))))).mp hm
  obtain ⟨x,hx⟩ := hi
  obtain ⟨w,_,hw,he⟩ := Finset.mem_convexHull'.mp (interior_subset hx)
  have hh' : f x = f (avg V) := by
    rw [← he,_root_.map_sum,sum_congr rfl (show ∀ p ∈ V, f (w p • p) = w p * f (avg V) from by
      intro p hp
      rw [map_smul,smul_eq_mul,sub_eq_zero.mp (ha p hp)]),← sum_mul,hw,one_mul]
  exact (hf x hx).ne hh'

theorem RegularBlock.inner_eq (h : RegularBlock u D) (hu : Function.Injective u)
    {i j} (hi : i ∈ D) (hj : j ∈ D) :
    ⟪u i-centre u D,u j-centre u D⟫ = radiusSqOf D - (dist (u i) (u j))^2/2 := by
  have he := norm_sub_sq_real (u i-centre u D) (u j-centre u D)
  rw [sub_sub_sub_cancel_right,h.radius hu i hi,h.radius hu j hj,← dist_eq_norm] at he
  linarith

theorem RegularBlock.diagonal (h : RegularBlock u D) (hu : Function.Injective u)
    (hi : (interior (patch u D)).Nonempty) (hs : E ⊆ D) (he : ¬ Clique u E) :
    Touch u D E := by
  unfold Clique at he
  push Not at he
  obtain ⟨i,hI,j,hJ,hn,hl⟩ := he
  have hd := (h.1.2 i (hs hI) j (hs hJ) hn).resolve_left hl
  have ht : D.card ≠ 4 := by
    rcases h.2 with ha|ha
    · exact (hl (ha.2 i (hs hI) j (hs hJ) hn)).elim
    omega
  have hh := norm_add_sq_real (u i-centre u D) (u j-centre u D)
  rw [h.radius hu i (hs hI),h.radius hu j (hs hJ),h.inner_eq hu (hs hI) (hs hJ),hd,
    Real.sq_sqrt (by norm_num),radiusSqOf,ite_eq_right ht] at hh
  have hz : u i-centre u D + (u j-centre u D) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hc : centre u D = (1/2:ℝ) • (u i+u j) := by
    linear_combination (norm := module) - (1/2:ℝ) • hz
  exact ⟨_,at_mid (mem_image_of_mem u hI) (mem_image_of_mem u hJ) hc,
    avg_inside (h.nonempty.image u) hi⟩

theorem RegularBlock.sided (h : RegularBlock u D) (hu : Function.Injective u)
    (hs : E ⊆ D) (he : Equilateral u E) : oneSide u D E := by
  let n := ∑ i ∈ E, (u i-centre u D)
  have height (j) (hj : j ∈ D) :
      ⟪n,u j-centre u D⟫ = 3*radiusSqOf D - (∑ i ∈ E, dist (u i) (u j)^2)/2 := by
    unfold n
    rw [sum_inner,sum_congr rfl (fun i hi => h.inner_eq hu (hs hi) hj),
      sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,he.1]
    norm_num
  have inside (j) (hj : j ∈ E) : ⟪n,u j-centre u D⟫ = 3*radiusSqOf D - 1 := by
    have hm (i) (hi : i ∈ E) : dist (u i) (u j)^2 = (1:ℝ) - if i = j then 1 else 0 := by
      by_cases hn : i = j
      · simp [hn]
      rw [he.2 i hi j hj hn,ite_eq_right hn];norm_num
    rw [height j (hs hj),sum_congr rfl hm,sum_sub_distrib,sum_ite_eq',ite_eq_left hj,
      sum_const,nsmul_eq_mul,he.1]
    norm_num
  obtain ⟨i,hi⟩ := card_pos.mp (by rw [he.1]; decide : 0 < E.card)
  refine ⟨i,hi,n,fun j hj => ?_,fun j hj hn => ?_⟩
  · rw [← sub_sub_sub_cancel_right (u j) (u i) (centre u D),inner_sub_right,inside _ hj,
      inside _ hi,sub_self]
  have ht : (∑ l ∈ E, (1:ℝ)) ≤ ∑ l ∈ E, dist (u l) (u j)^2 := by
    refine sum_le_sum fun l hl => ?_
    rcases h.1.2 l (hs hl) j hj (by rintro rfl;contradiction) with hh|hh <;>
      rw [hh] <;> norm_num
  rw [sum_const,nsmul_eq_mul,he.1] at ht
  rw [← sub_sub_sub_cancel_right (u j) (u i) (centre u D),inner_sub_right,height j hj,inside _ hi]
  norm_num at ht
  linarith

end Liu.Fold.Align

/-! ## RadialTriple — Face conditions by selection from three opposite vertex pairs of an octahedron -/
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

theorem octa_triple (h : MetricCell u D) (hc : D.card = 6)
    (ho : ∀ i ∈ D, ∃! j, j ∈ D ∧ dist (u i) (u j) = √2)
    (he : E ⊆ D) (hh : Clique u E) :
    ∃ G ⊆ D, E ⊆ G ∧ Equilateral u G := by
  let f := fun i => if hi : i ∈ D then (ho i hi).choose else i
  have hf (i) (hi : i ∈ D) : f i ∈ D ∧ dist (u i) (u (f i)) = √2 := by
    unfold f
    rw [dite_eq_left hi]
    exact (ho i hi).choose_spec.1
  have hff (i) (hi : i ∈ D) : f (f i) = i :=
    (ho (f i) (hf i hi).1).unique (hf _ (hf i hi).1) ⟨hi,by rw [dist_comm];exact (hf i hi).2⟩
  let P := D.powerset.filter fun G => E ⊆ G ∧ Clique u G
  obtain ⟨G,hG,hmax⟩ := exists_max_image P Finset.card
    ⟨E,mem_filter.mpr ⟨mem_powerset.mpr he,Subset.refl _,hh⟩⟩
  obtain ⟨hs,he',ht⟩ := mem_filter.mp hG
  have hg := mem_powerset.mp hs
  have hd : Disjoint G (G.image f) := by
    apply disjoint_left.mpr
    intro i hi hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have h₁ := (hf j (hg hj)).2
    have hn : j ≠ f j := by
      intro hn
      rw [← hn,dist_self] at h₁
      linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)]
    have h₂ := ht j hj (f j) hi hn
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hi : Set.InjOn f (G : Set (Fin N)) := by
    intro i hi j hj h'
    exact (hff i (hg hi)).symm.trans ((congrArg f h').trans (hff j (hg hj)))
  have hu : G ∪ G.image f = D := by
    apply Finset.Subset.antisymm
    · refine union_subset hg ?_
      intro i hh'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hh'
      exact (hf _ (hg hj)).1
    intro i hi
    by_contra hn
    have hn' : i ∉ G := fun hh => hn (mem_union_left _ hh)
    have hx (j) (hj : j ∈ G) : dist (u j) (u i) = 1 := by
      have hh' := h.2 j (hg hj) i hi (by rintro rfl;contradiction)
      apply hh'.resolve_right
      intro hh''
      exact hn (mem_union_right _ (mem_image.mpr
        ⟨j,hj,(ho j (hg hj)).unique (hf _ (hg hj)) ⟨hi,hh''⟩⟩))
    have hcl : Clique u (insert i G) := by
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · contradiction
      · rw [dist_comm];exact hx b hb'
      · exact hx a ha'
      exact ht a ha' b hb' hab
    have hlt := hmax (insert i G) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hg),
      he'.trans (subset_insert _ _),hcl⟩)
    rw [card_insert_of_notMem hn'] at hlt
    omega
  have ham := congrArg Finset.card hu
  rw [card_union_of_disjoint hd,card_image_iff.mpr hi,hc] at ham
  exact ⟨G,hg,he',by omega,ht⟩

theorem RegularBlock.test (h : RegularBlock u D) (hu : Function.Injective u)
    (hi : (interior (patch u D)).Nonempty) : CellTest u D := by
  refine ⟨h.1,hi,?_,fun _ hs he => h.sided hu hs he⟩
  intro E he _
  by_cases hh : Clique u E
  · rcases h.2 with ⟨hc,ht⟩|⟨hc,ht⟩
    · rcases le_or_gt E.card 3 with hl|hl
      · obtain ⟨G,hg,hs,hc'⟩ := exists_subsuperset_card_eq he hl (by omega)
        exact .inr ⟨G,hs,hg,hc',fun i hi j hj => ht i (hs hi) j (hs hj)⟩
      have heq := eq_of_subset_of_card_le he (by omega)
      subst E
      obtain ⟨c,hc⟩ := hi
      exact .inl ⟨c,interior_subset hc,hc⟩
    exact .inr (octa_triple h.1 hc ht he hh)
  exact .inl (h.diagonal hu hi he hh)

end Liu.Fold.Align

/-! ## RadialCover — Coverage by regular tetrahedra and octahedra suffices without an adjacency list -/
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

def regularCover (u : Fin N → Space) :=
  ∀ x ∈ ball (0:Space) 51, ∃ D, RegularBlock u D ∧ x ∈ patch u D

theorem regularCover.static (h : regularCover u) (hu : Function.Injective u) :
    ∃ A₀, StaticCover u A₀ := by
  let A₀ := (univ : Finset (Finset (Fin N))).filter fun D =>
    RegularBlock u D ∧ (interior (patch u D)).Nonempty
  have hc : IsClosed (tiles u A₀) := isClosed_biUnion_finset
    (fun D _ => (D.image u).finite_toSet.isClosed_convexHull ℝ)
  have ht : ∀ᵐ x ∂volume, x ∈ ball (0:Space) 51 → x ∈ tiles u A₀ := by
    have he : ∀ᵐ x ∂volume, ∀ D : Finset (Fin N), x ∈ patch u D → x ∈ interior (patch u D) :=
      eventually_all.mpr fun D => (hull_ae (D.image u)).mono (fun _ hx => hx.mp)
    filter_upwards [he] with x hx hx'
    obtain ⟨D,hD,hm⟩ := h x hx'
    exact Set.mem_iUnion₂.mpr ⟨D,mem_filter.mpr ⟨mem_univ _,hD,x,hx D hm⟩,hm⟩
  refine ⟨A₀,fun D hd => ?_,?_⟩
  · obtain ⟨_,hD,hI⟩ := mem_filter.mp hd
    exact hD.test hu hI
  intro x hx
  by_contra hn
  have hx' : x ∈ ball (0:Space) 51 := closedBall_subset_ball (by norm_num : (50:ℝ) < 51) hx
  have hh := (isOpen_ball.inter hc.isOpen_compl).measure_pos volume ⟨x,hx',hn⟩
  have hzero : volume {p | p ∈ ball (0:Space) 51 → p ∈ tiles u A₀}ᶜ = 0 := mem_ae_iff.mp ht
  apply hh.ne'
  apply measure_mono_null _ hzero
  intro p hp hp'
  exact hp.2 (hp' hp.1)

def RegularCriterion : Prop :=
  ∃ r : ℝ, 55 ≤ r ∧ ∀ N ≤ Mesh.siteCap (r+4), ∀ u : Fin N → Space,
    Exact r u → Covered r u → (Twelve r u ∨ Crowded r u) → regularCover u

theorem from_regular {r₀ s₀ : ℝ} (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (h : RegularCriterion) : Rim.Estimate r₀ s₀ := by
  obtain ⟨r,h₁,H⟩ := h
  exact from_static hw hs hr hrs ⟨r,h₁,fun N hN u hu hc ht => (H N hN u hu hc ht).static hu.inj⟩

end Liu.Fold.Align
