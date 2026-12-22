module

public import Packing.LayerLift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## RimAggregate — Summing repeated errors over the unit grid and removing the strictness parameter -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}


def fudge (I : Finset Space) : ℝ := 1 / ((I.card:ℝ)+1)
def eps (v : Charts K t A C) (I : Finset Space) (c : Space) :=
  v.ctl.e (cell c) + fudge I
def rate (C : ℝ) := 2/√3 * 10000 * (Mesh.siteCap 1*C+1)

theorem eps_lt (v : Charts K t A C) (I : Finset Space) (c : Space) :
    v.ctl.e (cell c) < eps v I c := lt_add_of_pos_right _ (by unfold fudge; positivity)

theorem fiber (h : UnitSet I) (j : Grid) :
    (I.filter fun c => cell c = j).card ≤ Mesh.siteCap 1 := by
  apply le_trans _ (Mesh.site_bound h (by norm_num : (0:ℝ) ≤ 1) (point j))
  apply card_le_card
  intro c hc
  obtain ⟨hm,rfl⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hm,by rw [mul_one]; exact cell_close _⟩

theorem total (v : Charts K t A C) (ht : 1 ≤ t) (h : UnitSet I)
    (hb : ∀ a ∈ I, cell a ∈ v.J) :
    2/√3*((∑ c ∈ I, 10000*eps v I c) + 0.0235*0) ≤ rate C * t := by
  have hh : (∑ c ∈ I, v.ctl.e (cell c)) ≤ (Mesh.siteCap 1:ℝ)*(C*t) := by
    rw [← sum_fiberwise_of_maps_to (g := cell) hb]
    apply le_trans _ (mul_le_mul_of_nonneg_left v.ctl.total (Nat.cast_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [sum_congr (s₁ := I.filter fun c => cell c = j) rfl
      (g := fun _ => v.ctl.e j) (fun c hc => congrArg v.ctl.e (mem_filter.mp hc).2),
      sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fiber h j)) (v.ctl.nn j hj)
  have hf : (I.card:ℝ) * fudge I ≤ 1 := by
    rw [fudge,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  unfold eps rate
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_zero,add_zero,
    mul_assoc (2/√3*10000),mul_assoc (2/√3)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

def sites (a : Atlas D Y L) := a.G.biUnion a.low

theorem sites_sub (a : Atlas D Y L) : sites a ⊆ Y := by
  intro p hp
  obtain ⟨i,_,hm⟩ := mem_biUnion.mp hp
  exact (mem_filter.mp hm).1

end Liu.Fold.Rim

/-! ## RimBuild — Uniform boundary charts for any family of actual windows -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}


theorem layer (a : Atlas D Y L) (hy : UnitSet Y) : Layer D (sites a) where
  pack := fun _ hp _ hq hn => hy (sites_sub a hp) (sites_sub a hq) hn
  inside := fun _ hp => a.contains (sites_sub a hp)
  range p hp := by
    obtain ⟨i,_,hm⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := depth_bounds (a.chart i).unit (a.chart i).lower (a.contains hp)
    exact ⟨h₁,h₂.trans hh.le⟩

variable (v : Charts K t A C) (a₀ : Atlas (dilate K t) Y L)

theorem in_band (hA : 3 ≤ A) (hc : c ∈ sites a₀) : cell c ∈ v.J := by
  obtain ⟨i,_,hm⟩ := mem_biUnion.mp hc
  obtain ⟨hp,hh⟩ := mem_filter.mp hm
  obtain ⟨b,hb,hd⟩ := near_edge v.closed (a₀.contains hp) (a₀.chart i).unit (a₀.chart i).lower hh
  change cell c ∈ (v.J : Set Grid)
  rw [v.exact_band]
  exact ⟨b,hb,by linarith [dist_triangle (point (cell c)) c b,dist_comm c (point (cell c)),cell_close c]⟩

/-- Six is an area parameter for each patch. No degree assumption is imposed. -/
def assemble (hy : UnitSet Y) (hA : 3 ≤ A) (ht : 1 ≤ t)
    [IsFiniteMeasure (surfaceMeasure K)] (hf : μH[2] (frontier K) ≠ ⊤) :
    a₀.Rim (Oler.S K*t^2) (rate C*t) where
  diagram := {
    I := sites a₀
    P := sites a₀
    good := sites a₀
    d := depth (dilate K t)
    m := fun _ => 6
    area := area K t (sites a₀)
    err := fun p => 10000*eps v (sites a₀) p
    degreeLoss := 0
    range := (layer a₀ hy).range
    aux := fun _ hp hn => (hn hp).elim
    degree := by simp
    cover := cover t _
    errors := total v ht (layer a₀ hy).pack (fun _ hp => in_band v a₀ hA hp)
    polygon := by
      intro p hp _
      have hj := in_band v a₀ hA hp
      have hs := v.ctl.nn _ hj
      have hw := v.ctl.wall _ hj
      have he := eps_lt v (sites a₀) p
      exact ⟨by norm_num,mul_nonneg (by norm_num) (hs.trans he.le),
        tile_bound (layer a₀ hy) hp (by linarith) hf v.closed hw v.large hs he
          (by linarith [hw.1,cell_close p,dist_triangle p (point (cell p)) (v.ctl.y (cell p))])⟩
    bad := fun _ hp hn => (hn hp).elim
  }
  covers i hi p hp := by
    have hm : p ∈ sites a₀ := mem_biUnion.mpr ⟨i,hi,hp⟩
    exact ⟨hm,hm,(depth_bounds (a₀.chart i).unit (a₀.chart i).lower
      (a₀.contains (mem_filter.mp hp).1)).2⟩

variable {r₀ s₀ : ℝ}

def build (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀) (h : Roundness r₀ s₀ K)
    (hy : UnitSet Y) (hA : 3 ≤ A) (ht : 1 ≤ t) :
    a₀.Rim (Oler.S K*t^2) (rate C*t) := by
  let k : Round K r₀ s₀ := ⟨hk,h.choose,hr,hrs,h.choose_spec.1,h.choose_spec.2⟩
  let _ : IsFiniteMeasure (surfaceMeasure K) := k.finite
  exact assemble v a₀ hy hA ht (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) Rays.unit_finite)
    (frontier_bound hk (hr.trans hrs) h.choose_spec.2))

end Liu.Fold.Rim

/-! ## RimCoherent — Common windows for identical heights and one exterior plane for all interior windows -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Flat.Charts Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


def Touch (D : Set Space) (L : ℝ) (i : Grid) :=
  ∃ x ∈ frontier D, dist (L • point i) x ≤ 2*L

abbrev WindowAt (Y : Finset Space) (d : Space → ℝ) :=
  Window Y (Y.filter (fun p => d p < 1/2)) {p | 0 ≤ d p} d

def model (Y : Finset Space) (d : Space → ℝ) (h : Nonempty (WindowAt Y d)) :
    WindowAt Y d := Classical.choice h

theorem model_same {d₁ d₂ : Space → ℝ} (h₁ : Nonempty (WindowAt Y d₁))
    (h₂ : Nonempty (WindowAt Y d₂)) (he : d₁ = d₂) :
    (model Y d₁ h₁).gather = (model Y d₂ h₂).gather := by subst d₂; rfl

structure Coherent (v : Atlas D Y L) : Prop where
  same : ∀ i k, v.depth i = v.depth k → (v.windows i).gather = (v.windows k).gather
  inner : ∀ i k, ¬ Touch D L i → ¬ Touch D L k → v.depth i = v.depth k
  outer : ∀ i, Touch D L i → (v.chart i).x ∈ frontier D ∧
    Inward D (v.chart i).x (v.chart i).n ∧ dist (L • point i) (v.chart i).x ≤ 2*L

theorem coherent (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hy : UnitSet Y) (hc : IsCompact D) (hd : (Y : Set Space) ⊆ D)
    (hn : ∀ x ∈ frontier D, ∃ z, Inward D x z) (hl : 6912 ≤ L) :
    ∃ v : Atlas D Y L, Coherent v := by
  have hp : 0 < L := by linarith
  obtain ⟨G,hG,ht⟩ := cover_exists hc hp
  obtain ⟨x,hx⟩ := distant hc
  have hu : ∀ p ∈ D, 0 ≤ height x pole p := fun p h => le_trans (by norm_num) (hx p h)
  have choice (i : Grid) : ∃ w : ChartAt Y D L i,
      (Touch D L i → w.x ∈ frontier D ∧ Inward D w.x w.n ∧ dist (L • point i) w.x ≤ 2*L) ∧
      (¬ Touch D L i → height w.x w.n = height x pole) := by
    by_cases he : Touch D L i
    · obtain ⟨p,hp,hd'⟩ := he
      obtain ⟨m,hm⟩ := hn p hp
      obtain ⟨w⟩ := half_window hw hs hy hm.unit (fun _ h => hm.lower _ (hd h))
      exact ⟨⟨p,m,hm.unit,hm.lower,w,half p m,
        Or.inr ⟨p,m,hp,hm,by linarith,rfl⟩,fun _ => rfl,fun _ => ⟨hp,hm,hd'⟩⟩,
        fun _ => ⟨hp,hm,hd'⟩,fun h => (h ⟨p,hp,hd'⟩).elim⟩
    obtain ⟨w⟩ := half_window hw hs hy pole_norm (fun _ h => hu _ (hd h))
    refine ⟨⟨x,pole,pole_norm,hu,w,D,Or.inl rfl,?_,?_⟩,fun h => (he h).elim,fun _ => rfl⟩
    · intro hi
      have hh := (window_cases hc.isClosed hi).resolve_right he
      exact (full_hat hp (hh.trans (show D ⊆ half x pole from fun p h => hu p h))).trans
        (full_hat hp hh).symm
    rintro ⟨p,h⟩
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact False.elim ((hx p (hd h)).not_gt h')
  choose w hw₁ hw₂ using choice
  let f := fun i => height (w i).x (w i).n
  have hW (i) : Nonempty (WindowAt Y (f i)) := ⟨(w i).data⟩
  let g : ∀ i, ChartAt Y D L i := fun i => { w i with data := model Y (f i) (hW i) }
  exact ⟨⟨hl,hd,G,hG,ht,g⟩,fun i k h => model_same (hW i) (hW k) h,
    fun i k hi hk => (hw₂ i hi).trans (hw₂ k hk).symm,hw₁⟩

end Liu.Fold.Rim

/-! ## RimCancel — Exact cancellation of fine grid test sums outside the boundary band -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


def close (L : ℝ) (j i : Grid) := dist (point i) (L⁻¹ • point j) ≤ 3

theorem close_le (hp : 0 < L) (h : close L j i) :
    dist (L • point i) (point j) ≤ 3*L := by
  have he : dist (L • point i) (L • (L⁻¹ • point j)) ≤ 3*L := by
    rw [dist_smul₀,Real.norm_of_nonneg hp.le,mul_comm]
    exact mul_le_mul_of_nonneg_right h hp.le
  rwa [smul_inv_smul₀ hp.ne'] at he

def flux (v : Atlas D Y L) (j : Grid) :=
  ∑ i ∈ v.G, (v.marks j i).test L i

theorem regroup (v : Atlas D Y L) (j : Grid) :
    flux v j = ∑ i ∈ v.G.filter (close L j), ((v.windows i).gather j).test L i := by
  unfold flux
  rw [← sum_subset (filter_subset (close L j) v.G) (by
    intro i hi hn
    have hh : ¬ close L j i := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    unfold close at hh
    rw [Atlas.marks,Window.active,ite_eq_right hh,null_test])]
  exact sum_congr rfl fun i _ => Window.active_test _ (by linarith [v.large]) j i

theorem cancel_same (v : Atlas D Y L) (j : Grid) (M : LocalMark)
    (hm : ∀ i ∈ v.G, close L j i → (v.windows i).gather j = M)
    (hs : M.Seen L v.G) (hq : M.q = point j) (hr : M.r = 12) :
    flux v j = 0 := by
  unfold flux
  refine (sum_congr rfl ?_).trans (M.cancel L v.G hs)
  intro i hi
  by_cases h : close L j i
  · unfold close at h
    rw [Atlas.marks,Window.active,ite_eq_left h,hm i hi h]
  unfold close at h
  rw [Atlas.marks,Window.active,ite_eq_right h,null_test]
  have hv (p : Space) (hp : dist p M.q ≤ M.r) : hat L p i = 0 := by
    by_contra hn
    apply h
    have hh := Flat.hat_range v.positive (lt_of_le_of_ne (hat_nn ..) (Ne.symm hn))
    rw [hq,hr] at hp
    have ht : dist (L • point i) (L • (L⁻¹ • point j)) ≤ 3*L := by
      rw [smul_inv_smul₀ v.positive.ne']
      linarith [dist_triangle (L • point i) p (point j),v.large]
    rw [dist_smul₀,Real.norm_of_nonneg v.positive.le] at ht
    exact le_of_mul_le_mul_left (ht.trans_eq (mul_comm ..)) v.positive
  rw [Mark.test,integral_eq_zero_of_ae (M.left.mono fun p hp => hv p hp),
    integral_eq_zero_of_ae (M.right.mono fun p hp => hv p hp),sub_zero]

theorem away (v : Atlas D Y L) (hv : Coherent v) (hd : IsClosed D)
    (hj : j ∉ band D (100*L)) : flux v j = 0 := by
  by_cases h : ∃ i ∈ v.G, close L j i
  swap
  · rw [regroup,filter_eq_empty_iff.mpr (by push Not at h; exact h),sum_empty]
  obtain ⟨i,hi,hc⟩ := h
  have inner (k : Grid) (hk : close L j k) : ¬ Touch D L k := by
    rintro ⟨b,hb,hh⟩
    refine hj ⟨b,hb,?_⟩
    linarith [dist_triangle_left (point j) b (L • point k),
      close_le v.positive hk,dist_comm (point j) (L • point k),dist_comm b (L • point k),v.large]
  have inside (p : Space) (hp : dist p (point j) ≤ 12) : cube L p ⊆ v.G := by
    obtain ⟨b,hb,hh⟩ := v.touch i hi
    have hb' : b ∈ closedBall (point j) (100*L) := by
      rw [mem_closedBall]
      linarith [dist_triangle_left b (point j) (L • point i),close_le v.positive hc,
        dist_comm b (L • point i),dist_comm (point j) (L • point i),v.large]
    apply v.cover
    by_contra hn
    obtain ⟨u,hu,hf⟩ := cross_frontier hd (convex_closedBall ..).isPreconnected
      hb' (mem_closedBall.mpr (hp.trans (by linarith [v.large]))) hb (fun h => hn (interior_subset h))
    exact hj ⟨u,hf,(dist_comm ..).trans_le (mem_closedBall.mp hu)⟩
  let M := (v.windows i).gather j
  exact cancel_same v j M
    (fun k _ hk => congrFun (hv.same k i (hv.inner k i (inner k hk) (inner i hc))) j)
    ⟨M.left.mono fun p h => inside p h,M.right.mono fun p h => inside p h⟩ rfl rfl

end Liu.Fold.Rim

/-! ## RimBudget — Removing high-loss and insufficiently flat sites from the comparison -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


def price (R : ℝ) := 800*((Flat.multiplicity R:ℝ)+1)
theorem price_pos (R : ℝ) : 0 < price R := by unfold price; positivity

variable (v : Atlas D Y L) (w : v.Rim s e)

theorem uniform (j : Grid) : |flux v j| ≤ commonBound/L := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (div_le_div_of_nonneg_right (v.local_bound j) v.positive.le)
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  let m := v.marks j i
  have h := m.small L v.positive m.q i m.r m.nn m.left m.right
  unfold LocalMark.scale
  rw [← mul_div_assoc] at h
  exact h

theorem spent (R : ℝ) :
    ∑ j ∈ v.J, (v.ledger w R).value j / price R ≤
      0.02*((v.edge w).total + (v.edge w).T) := by
  rw [← sum_div,div_le_iff₀ (price_pos R)]
  have h := (v.ledger w R).balance v.J
  change (∑ j ∈ v.J, (v.ledger w R).value j) ≤ (Flat.multiplicity R:ℝ)*(v.edge w).total +
    16*(Flat.multiplicity R:ℝ)*(v.edge w).T at h
  unfold price
  linarith only [h,(v.edge w).total_nn,(v.edge w).loss_sum_nn,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Flat.multiplicity R)) (v.edge w).total_nn]

def cutoff (L R : ℝ) := commonBound/L*price R

theorem high {j : Grid} (h : cutoff L R ≤ (v.ledger w R).value j) :
    flux v j ≤ (v.ledger w R).value j / price R :=
  (le_abs_self _).trans ((uniform v j).trans ((le_div_iff₀ (price_pos R)).mpr h))

def factor (L δ B : ℝ) := max B (commonBound/L/δ)

theorem rough {δ B : ℝ} (hd : 0 < δ) (hx : δ ≤ x) (j : Grid) :
    flux v j ≤ factor L δ B * x := by
  have hh : 0 ≤ commonBound/L/δ := div_nonneg (div_nonneg commonBound_nn v.positive.le) hd.le
  have hm := mul_le_mul (le_max_right B (commonBound/L/δ)) hx hd.le
    (hh.trans (le_max_right _ _))
  rw [div_mul_cancel₀ _ hd.ne'] at hm
  exact (le_abs_self _).trans ((uniform v j).trans hm)

def deviation (a : Charts K t A C) (j : Grid) :=
  if j ∈ a.J then a.ctl.e j else 0

theorem dev_nn (a : Charts K t A C) (j : Grid) : 0 ≤ deviation a j := by
  unfold deviation
  split
  · exact a.ctl.nn _ ‹_›
  exact le_rfl

theorem dev_sum (a : Charts K t A C) (J : Finset Grid) :
    ∑ j ∈ J, deviation a j ≤ C*t := by
  unfold deviation
  rw [← sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg (fun _ hj => (mem_filter.mp hj).2)
    (fun j hj _ => a.ctl.nn j hj)).trans a.ctl.total

end Liu.Fold.Rim

/-! ## RimSum — Summing one-sided comparisons in the boundary band -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


variable (a₀ : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
  (w : v.Rim s e) {δ B : ℝ}

/-- Only small-error, low-loss sites require comparison. Nearby loss can pay part of the error. -/
def Clean (R δ B : ℝ) : Prop :=
  ∀ j ∈ v.J, j ∈ a₀.J → a₀.ctl.e j < δ → (v.ledger w R).value j < cutoff L R →
    flux v j ≤ (v.ledger w R).value j / price R + B * a₀.ctl.e j

theorem column (hv : Coherent v) (hd : 0 < δ) (hb : 0 ≤ B) (h : Clean a₀ v w R δ B)
    (j : Grid) (hj : j ∈ v.J) :
    flux v j ≤ (v.ledger w R).value j / price R + factor L δ B * deviation a₀ j := by
  have h₁ := div_nonneg ((v.ledger w R).nonneg j) (price_pos R).le
  have h₂ := mul_nonneg (hb.trans (le_max_left B (commonBound/L/δ))) (dev_nn a₀ j)
  by_cases hu : j ∈ a₀.J
  swap
  · have hn : j ∉ band (dilate K t) (100*L) := by rw [← a₀.exact_band]; exact hu
    rw [away v hv a₀.closed hn]
    exact add_nonneg h₁ h₂
  by_cases hi : (v.ledger w R).value j < cutoff L R
  swap
  · exact (high v w (le_of_not_gt hi)).trans (le_add_of_nonneg_right h₂)
  rw [deviation,ite_eq_left hu]
  rcases lt_or_ge (a₀.ctl.e j) δ with hl|hl
  · exact (h j hj hu hl hi).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left ..) (a₀.ctl.nn j hu)))
  exact (rough v hd hl j).trans (le_add_of_nonneg_left h₁)

theorem sum_flux (hv : Coherent v) (hd : 0 < δ) (hb : 0 ≤ B) (h : Clean a₀ v w R δ B) :
    ∑ j ∈ v.J, flux v j ≤
      0.02*((v.edge w).total + (v.edge w).T) + factor L δ B*C*t := by
  have hh := sum_le_sum (column a₀ v w hv hd hb h)
  rw [sum_add_distrib,← mul_sum] at hh
  rw [mul_assoc (factor L δ B)]
  exact hh.trans (add_le_add (spent v w R)
    (mul_le_mul_of_nonneg_left (dev_sum ..) (hb.trans (le_max_left ..))))

def gap {D : Set Space} (v : Atlas D Y L) := 2*√2*∑ i ∈ v.G,
  (inside (v.chart i).region L i - inside D L i)

theorem gap_le (a : Charts K t (100*l) C) (u : Atlas (dilate K t) Y l) (hl : 0 < l) :
    gap u ≤ wallCoeff l C * t := by
  unfold gap wallCoeff
  rw [mul_assoc (2*√2),mul_assoc _ C t]
  exact mul_le_mul_of_nonneg_left (total_gap a hl _ _ (fun i _ => (u.chart i).valid)) (by positivity)

theorem identity (hk : Body K) :
    2*((Y.card:ℝ)-√2*volume.real (dilate K t)) =
      (∑ j ∈ v.J, flux v j) - (v.edge w).T + (v.edge w).Z + gap v := by
  have hc : IsCompact (dilate K t) := hk.1.image (by fun_prop)
  have : IsFiniteMeasure (volume.restrict (dilate K t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  have hv : (∑ i ∈ v.G, inside (dilate K t) L i) = volume.real (dilate K t) := by
    have hh := average (L := L) (G := v.G) (volume.restrict (dilate K t))
      ((ae_restrict_mem hc.measurableSet).mono fun p hp => v.cover p hp)
    simpa only [inside,measureReal_def,Measure.restrict_apply_univ] using hh
  have hx : ∑ i ∈ v.G, ∑ p ∈ Y, hat L p i = (Y.card:ℝ) := by
    rw [sum_comm,sum_congr rfl (fun p hp => hats (v.cover p (v.contains hp)))]
    simp
  change _ = _ - (∑ i ∈ v.G, v.loss i) + (∑ i ∈ v.G, ∑ p ∈ v.low i, hat L p i) + _
  unfold flux gap
  rw [sum_comm,sum_congr rfl (fun i hi => v.balance hi)]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hv,hx]
  ring

end Liu.Fold.Rim

/-! ## RimResult — One-sided local criterion for Theorem A without global chart or reference measure assumptions -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


variable {r₀ s₀ : ℝ}

theorem wide (hl : 6912 ≤ l) : 3 ≤ 100*(l:ℝ) := by
  have hp : (6912:ℝ) ≤ l := by exact_mod_cast hl
  linarith

/-- Compatible windows, boundary charts and reserves follow from the two upstream local inequalities. -/
theorem system (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀) (h : Roundness r₀ s₀ K)
    (ht : 1 ≤ t) (hy : Fits K t Y) (hl : 6912 ≤ l)
    (a₀ : Charts K t (100*l) C) :
    ∃ v : Atlas (dilate K t) Y l, Coherent v ∧
      ∃ w : v.Rim (Oler.S K*t^2) (rate C*t),
        (v.edge w).Z - 0.96*(v.edge w).T ≤
          2/√3*(Oler.S K*t^2) - 0.04*(v.edge w).total + rate C*t ∧
        ∀ j ∉ a₀.J, flux v j = 0 := by
  obtain ⟨v,hv⟩ := coherent (D := dilate K t) hw hs hy.1 (hk.1.image (by fun_prop)) hy.2 a₀.support
    (show (6912:ℝ) ≤ l by exact_mod_cast hl)
  let w := build a₀ v hk hr hrs h hy.1 (wide hl) ht
  refine ⟨v,hv,w,v.reserve w,fun j hj => away v hv a₀.closed ?_⟩
  rw [← a₀.exact_band]
  exact hj

/-- Only signed test sums near a common fine grid site remain. The construction supplies all patches, accounting terms and thresholds. -/
def Matching (hr : 0 < r₀) (hrs : r₀ < s₀) : Prop :=
  ∃ (l : ℕ) (t₀ R δ B : ℝ) (hl : 6912 ≤ l), 0 < δ ∧ 0 ≤ B ∧
    ∀ K (hk : Body K) (h : Roundness r₀ s₀ K),
      ∀ t : ℝ, ∀ ht : 1 ≤ t, t₀ ≤ t → ∀ Y, ∀ hy : Fits K t Y,
        ∀ a₀ : Charts K t (100*l) (coeff r₀ s₀ (100*l)),
          ∃ v : Atlas (dilate K t) Y l, Coherent v ∧
            Clean a₀ v (build a₀ v hk hr hrs h hy.1 (wide hl) ht) R δ B

theorem windows (hr : 0 < r₀) (hrs : r₀ < s₀) (m : Matching hr hrs) :
    Link.WindowEstimates r₀ s₀ := by
  obtain ⟨l,t₀,R,δ,B,hl,hd,hb,h⟩ := m
  let C := coeff r₀ s₀ (100*l)
  have hp : 0 < l := by omega
  have ha : 1 ≤ 100*(l:ℝ) := by linarith [wide hl]
  refine ⟨max t₀ (20*(100*l)),rate C,factor l δ B*C,wallCoeff l C,?_⟩
  intro K hk hk' t ht h₀ X hx
  obtain ⟨a₀⟩ := lemma41 hk hr hrs hk' ha (max_le_iff.mp h₀).2
  obtain ⟨v,hv,hc⟩ := h K hk hk' t ht (max_le_iff.mp h₀).1 X hx a₀
  let w := build a₀ v hk hr hrs hk' hx.1 (wide hl) ht
  let F := ∑ j ∈ v.J, flux v j
  let T := (v.edge w).T
  have ht' : 0 ≤ T := (v.edge w).loss_sum_nn
  have hf : F ≤ 0.02*((v.edge w).total + T) + factor l δ B*C*t :=
    sum_flux a₀ v w hv hd hb hc
  have he := identity v w hk
  rw [volume_dilate K (by linarith)] at he
  have hR := v.reserve w
  refine ⟨(v.edge w).total,T+max (-F) 0,max F 0,(v.edge w).Z,gap v,(v.edge w).total_nn,
    add_nonneg ht' (le_max_right ..),?_,?_,?_,gap_le a₀ v hp⟩
  · change _ = F - T + _ + _ at he
    linarith only [he,max_zero_sub_max_neg_zero_eq_self F]
  · change (v.edge w).Z - 0.96*T ≤ _ at hR
    linarith only [hR,show 0 ≤ max (-F) 0 from le_max_right ..]
  · rw [abs_of_nonneg (le_max_right ..)]
    have hz : 0 ≤ factor l δ B*C*t := by
      have htC : 0 ≤ C*t := (sum_nonneg a₀.ctl.nn).trans a₀.ctl.total
      rw [mul_assoc]
      exact mul_nonneg (hb.trans (le_max_left ..)) htC
    exact max_le (by linarith only [hf,show 0 ≤ max (-F) 0 from le_max_right ..])
      (by linarith only [hz,ht',(v.edge w).total_nn,show 0 ≤ max (-F) 0 from le_max_right ..])

theorem linear (hr : 0 < r₀) (hrs : r₀ < s₀) (m : Matching hr hrs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K, Body K → Roundness r₀ s₀ K → ∀ t : ℝ, 1 ≤ t →
      (NK K t:ℝ) ≤ √2*Oler.V K*t^3 + Oler.S K/√3*t^2 + C*t :=
  Link.linear_max (windows hr hrs m)

end Liu.Fold.Rim

/-! ## RimReach — Restricting coarse hat support to locate planes affecting each fine grid site -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


theorem tight {p : Space} (hl : 0 < L) (h : 0 < hat L p i) :
    dist (L • point i) p ≤ 1.75*L := by
  have hp (k : Fin 3) : 0 < tent (p k/L) (i k) := by
    by_contra! hh
    exact h.ne' (prod_eq_zero (mem_univ k) (le_antisymm hh (tent_nn _ _)))
  have hh (k : Fin 3) : dist ((L • point i) k) (p k) ^ 2 ≤ L^2 := by
    apply pow_le_pow_left₀ dist_nonneg _ 2
    change dist (L*(i k:ℝ)) (p k) ≤ L
    rw [Real.dist_eq,abs_le]
    have hs := (lt_max_iff.mp (hp k)).resolve_left (lt_irrefl _)
    have he := (abs_lt.mp (show |p k/L-i k| < 1 by linarith))
    have h₁ := (lt_div_iff₀ hl).mp (show (i k:ℝ)-1 < p k/L by linarith)
    have h₂ := (div_lt_iff₀ hl).mp (show p k/L < (i k:ℝ)+1 by linarith)
    constructor <;> linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith [hh 0,hh 1,hh 2,sq_nonneg L]

def reach (L : ℝ) (j i : Grid) := dist (L • point i) (point j) ≤ 1.8*L

variable (v : Atlas D Y L)

theorem compact_flux (j : Grid) :
    flux v j = ∑ i ∈ v.G.filter (reach L j), ((v.windows i).gather j).test L i := by
  unfold flux
  have he (i) : (v.marks j i).test L i = ((v.windows i).gather j).test L i :=
    Window.active_test _ (by linarith [v.large]) _ _
  rw [sum_congr rfl (fun i _ => he i)]
  symm
  apply sum_subset (filter_subset ..)
  intro i hi hn
  have hh : ¬ reach L j i := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
  have hv (p : Space) (hp : dist p (point j) ≤ 12) : hat L p i = 0 := by
    by_contra h
    have ht := tight v.positive (lt_of_le_of_ne (hat_nn ..) (Ne.symm h))
    apply hh
    unfold reach
    linarith [v.large,dist_triangle (L • point i) p (point j)]
  let M := (v.windows i).gather j
  rw [Mark.test,integral_eq_zero_of_ae (M.left.mono fun p hp => hv p hp),
    integral_eq_zero_of_ae (M.right.mono fun p hp => hv p hp),sub_zero]

theorem force_touch (hd : IsClosed D) (hp : a ∈ sites v)
    (hr : R ≤ L/10) (hj : dist (point j) a ≤ R) (hi : reach L j i) : Touch D L i := by
  obtain ⟨k,_,hm⟩ := mem_biUnion.mp hp
  obtain ⟨ha,hh⟩ := mem_filter.mp hm
  obtain ⟨b,hb,hs⟩ := near_edge hd (v.contains ha) (v.chart k).unit (v.chart k).lower hh
  refine ⟨b,hb,?_⟩
  unfold reach at hi
  linarith [dist_triangle (L • point i) (point j) b,dist_triangle (point j) a b,v.large]

theorem touch_range (hv : Coherent v) (hi : reach L j i) (h : Touch D L i) :
    dist (point j) (v.chart i).x ≤ 100*L ∧ Inward D (v.chart i).x (v.chart i).n := by
  obtain ⟨_,hs,hd⟩ := hv.outer i h
  unfold reach at hi
  exact ⟨by linarith [dist_triangle (point j) (L • point i) (v.chart i).x,
    dist_comm (point j) (L • point i),v.large],hs⟩

end Liu.Fold.Rim

/-! ## RimStable — Consistent shallow-site selection in every relevant window around a low-loss site -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)

theorem depth_gap (hv : Coherent v) (hj : j ∈ u.J) (he : u.ctl.e j ≤ 0.05)
    (hi : reach L j i) (ho : Touch (dilate K t) L i) (hp : a ∈ Y)
    (hd : dist (point j) a ≤ 100*L) :
    v.depth i a ≤ depth (dilate K t) a + 3*u.ctl.e j := by
  obtain ⟨hx,hn⟩ := touch_range v hv hi ho
  have ha := u.near hj hd
  have hw := u.ctl.wall _ hj
  have hh := height_bound hw hn u.large (u.ctl.nn _ hj) (by linarith [u.large])
    (by linarith [u.near hj hx,u.large]) (p := a) (by linarith [u.large])
  have hz := depth_lower hw (u.ctl.nn _ hj) (v.contains hp) (by
    rw [dist_eq_norm]; linarith [u.large])
  unfold Atlas.depth
  linarith [(abs_le.mp hh).1]

variable {r₀ s₀ : ℝ} (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀)
  (h : Roundness r₀ s₀ K) (hy : UnitSet Y) (ha : 3 ≤ 100*L) (ht : 1 ≤ t)

theorem stable (hv : Coherent v) (hj : j ∈ u.J) (he : u.ctl.e j ≤ 0.05)
    (hj' : j ∈ v.J) (hl : (v.ledger (build u v hk hr hrs h hy ha ht) R).value j < 1/4)
    (hR : R ≤ L/10) (hd : dist (point j) a ≤ R) (hi : reach L j i) (hG : i ∈ v.G) :
    a ∈ v.low i ↔ a ∈ sites v := by
  constructor
  · exact fun hp => mem_biUnion.mpr ⟨i,hG,hp⟩
  intro hp
  have hm := sites_sub v hp
  have ho := force_touch v u.closed hp hR hd hi
  have hg := depth_gap u v hv hj he hi ho hm (by linarith [v.large])
  have hx : depth (dilate K t) a < 1/4 :=
    (v.low_boundary (build u v hk hr hrs h hy ha ht) hj' hl (by norm_num) hp hd).2.1
  exact mem_filter.mpr ⟨hm,show v.depth i a < 1/2 by linarith⟩

theorem no_switch (hv : Coherent v) (hj : j ∈ u.J) (he : u.ctl.e j ≤ 0.05)
    (hj' : j ∈ v.J) (hl : (v.ledger (build u v hk hr hrs h hy ha ht) R).value j < 1/4)
    (hR : R ≤ L/10) (hp : a ∈ Y) (hd : dist (point j) a ≤ R)
    (hi : reach L j i) (hG : i ∈ v.G) :
    (a ∈ sites v ∧ v.depth i a < 0.4) ∨ (a ∉ sites v ∧ 1/2 ≤ v.depth i a) := by
  by_cases hs : a ∈ sites v
  · have ho := force_touch v u.closed hs hR hd hi
    have hg := depth_gap u v hv hj he hi ho hp (by linarith [v.large])
    have hx : depth (dilate K t) a < 1/4 :=
      (v.low_boundary (build u v hk hr hrs h hy ha ht) hj' hl (by norm_num) hs hd).2.1
    exact Or.inl ⟨hs,by linarith⟩
  refine Or.inr ⟨hs,le_of_not_gt fun hh => hs ?_⟩
  exact mem_biUnion.mpr ⟨i,hG,mem_filter.mpr ⟨hp,hh⟩⟩

end Liu.Fold.Rim
