module

public import Packing.LayerInduct

/-! ## LayerReach — Bounding the number of contact graph steps toward a target by the support function -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 
variable {m₀ : ℕ}

theorem shell_zero (h : Shell (atSite X p)) : kappa X p = 0 := by
  have he := h.sum
  unfold atSite at he
  rw [sum_image (show Set.InjOn (fun x => x-p) ↑(shell X p) from
    fun x _ y _ he => sub_left_inj.mp he)] at he
  apply sub_eq_zero.mpr
  refine he.symm.trans ((sum_congr (s₂ := shell X p) (g := value p) rfl ?_).trans
    (sum_subset (filter_subset _ _) ?_))
  · intro q _
    rw [value,value,zero_sub,norm_neg,norm_sub_rev]
  intro q hq hn
  have hd : 63/50 ≤ ‖p-q‖ := le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hq,hh⟩)
  rw [value,kiss,max_eq_left (by linarith : (63/50-‖p-q‖)/(13/50) ≤ 0)]

theorem Stack.nearer (h : Stack (atSite X p) n) (hw : WeightedKissing) (hx : UnitSet X)
    (hp : p ∈ X) (ha : a ∈ X) (hn : p ≠ a) :
    ∃ x ∈ atSite X p, dist (p+x) a ≤ dist p a - 1/10 := by
  by_cases hd : ‖p-a‖ < 63/50
  · have hh : a ∈ Liu.Fold.Align.shell X p := mem_filter.mpr ⟨mem_erase.mpr ⟨hn.symm,ha⟩,hd⟩
    exact ⟨_,here hh,by rw [add_sub_cancel,dist_self,dist_eq_norm];linarith [shell_sep hx hp hh]⟩
  rw [norm_sub_rev] at hd
  obtain ⟨q,hq,hq'⟩ := surrounds hw hx hp (shell_zero h.shell) (a-p) (sub_ne_zero.mpr hn.symm)
  refine ⟨_,here hq,?_⟩
  rw [add_sub_cancel,dist_comm q,dist_comm p,dist_eq_norm,dist_eq_norm,
    show a-q = a-p-(q-p) by abel]
  apply le_of_sq_le_sq _ (by linarith)
  rw [norm_sub_sq_real,h.contacts (here hq)]
  nlinarith

theorem Thick.reach (h : Thick X p n (m₀+1)) (hi : Interior X p (m₀+1))
    (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X) (ha : a ∈ X)
    (hd : dist p a ≤ (m₀:ℝ)/10) : Patch X a n := by
  induction m₀ generalizing p with
  | zero =>
    have hpa : p = a := dist_le_zero.mp (by simpa using hd)
    exact hpa ▸ h.patch
  | succ k ih =>
    by_cases hpa : p = a
    · exact hpa ▸ h.patch
    obtain ⟨x,hx',he⟩ := h.center.nearer hw hx hp ha hpa
    exact ih (h.next hi hx') (hi.shift (h.center.contacts hx')) (point_of hx')
      (by push_cast at hd;linarith)

end Stratum

end Liu.Fold.Align
end
end

/-! ## LayerDisk — Supporting triples from a hexagonal disk in the first layer -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

open Stratum

def HasDisk (r : ℝ) (u : Fin N → Space) :=
  ∃ p ∈ cloud u, ∃ (n : Space) (m : ℕ), ‖p‖ + m + 1 < r ∧ ‖p‖ + 52 ≤ (m:ℝ)/10 ∧
    Disk (cloud u) p n (m+1)

theorem HasDisk.diagonal (h : HasDisk r u) (hw : WeightedKissing) (hu : Exact r u) :
    DiagonalLaw u := by
  obtain ⟨p,hp,n,m,hm,hm',hd⟩ := h
  have hi : Interior (cloud u) p (m+1) := by
    intro q hq hq'
    apply atSite_shell hu.unit hq (hu.tight hq _)
    push_cast at hq'
    rw [dist_comm,dist_eq_norm] at hq'
    linarith [norm_le_norm_sub_add q p]
  intro a ha ha' T _ ht hn
  have hh : dist p a ≤ (m:ℝ)/10 := by
    rw [dist_eq_norm]
    linarith [norm_sub_le p a]
  exact ((hd.start hp hi).reach hi hw hu.unit hp ha hh).diagonal ha ht hn

theorem HasDisk.regular (h : HasDisk r u) (hw : WeightedKissing) (hu : Exact r u)
    (hr : 55 ≤ r) (hc : Covered r u) : regularCover u :=
  ((h.diagonal hw hu).mirror hu.unit).regular hw hu hr hc

end Liu.Fold.Align
end
end

/-! ## LayerRemove — A reflected site costs at most one unit of weight and the remaining contacts force descent -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

theorem remove_one (hx : UnitSet X) (hp : p ∈ X) (q : Space) :
    kappa (insert p ((shell X p).erase q)) p ≤ kappa X p + 1 := by
  have hn : p ∉ shell X p := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have h : ∑ c ∈ shell X p, value p c = ∑ c ∈ X.erase p, value p c := by
    refine sum_subset (filter_subset _ _) ?_
    intro a ha hn
    have hd : 63/50 ≤ ‖p-a‖ := le_of_not_gt fun hh => hn (mem_filter.mpr ⟨ha,hh⟩)
    rw [value,kiss,max_eq_left (by linarith : (63/50-‖p-a‖)/(13/50) ≤ 0)]
  unfold kappa
  rw [erase_insert (fun h => hn (mem_of_mem_erase h)),← h]
  by_cases hq : q ∈ shell X p
  · have he := add_sum_erase _ (value p) hq
    have hv : value p q ≤ 1 := max_le (by norm_num) (by linarith [shell_sep hx hp hq])
    linarith
  rw [erase_eq_of_notMem hq]
  linarith

theorem descending (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X)
    (he : kappa X p < 0.01) (hn : ‖n‖ = 1) (q : Space) :
    ∃ a ∈ shell X p, a ≠ q ∧ 0.05 ≤ ⟪-n,a-p⟫ := by
  have ht : 0.05 < Link.Depth.angle 1.15 := by
    have h₁ : 0.98 ≤ Link.Depth.height 1.15 := by
      unfold Link.Depth.height
      exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h₂ : √((1-(1.15:ℝ)^2/4)/(3*1.15^2)) ≤ 0.42 := by
      rw [sqrt_le_iff];norm_num
    unfold Link.Depth.angle;linarith
  by_contra! hh
  have hs : insert p ((shell X p).erase q) ⊆ X := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hp
    exact mem_of_mem_erase (mem_filter.mp (mem_of_mem_erase ha)).1
  have ha : ∀ a ∈ insert p ((shell X p).erase q), ⟪-n,a-p⟫ < Link.Depth.angle 1.15 := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · simpa using (show 0 < Link.Depth.angle 1.15 by linarith)
    exact (hh _ (mem_erase.mp ha).2 (mem_erase.mp ha).1).trans ht
  have hl := Link.Depth.test hw (fun _ ha _ hb => hx (hs ha) (hs hb)) (mem_insert_self ..)
    (by norm_num) (by norm_num) (by rwa [norm_neg]) (by linarith) ha
  norm_num [kiss] at hl
  linarith [remove_one hx hp q]

end Liu.Fold.Align
end
end

/-! ## LayerDrop — Descent toward the support plane cannot jump to another site's reflection -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable (v : Atlas D Y L) 

theorem skip_copy (hy : UnitSet Y) (hp : p ∈ Y) (hd : 1/2 ≤ v.depth i p)
    (ha : a ∈ shell (Rim.reflected v i) p)
    (hne : a ≠ Flat.mirror (v.chart i).x (v.chart i).n p) : a ∈ Y := by
  rcases mem_union.mp (mem_of_mem_erase (mem_filter.mp ha).1) with hh|hh
  · exact hh
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hh
  have hn : p ≠ q := fun e => hne (congrArg _ e.symm)
  have hs := hy hp (mem_filter.mp hq).1 hn
  have hz := (mem_filter.mp hq).2
  have he := (mem_filter.mp ha).2
  have hu : ‖p-Flat.mirror (v.chart i).x (v.chart i).n q‖^2 < (63/50:ℝ)^2 :=
    pow_lt_pow_left₀ he (norm_nonneg _) (by decide)
  have hh : ⟪p-q,(v.chart i).n⟫ = v.depth i p - v.depth i q := by
    rw [Atlas.depth,height,height,← inner_sub_left,sub_sub_sub_cancel_right]
  rw [Flat.mirror,← sub_add, norm_add_sq_real,norm_smul,Real.norm_eq_abs,
    (v.chart i).unit,mul_one,sq_abs,real_inner_smul_right,hh] at hu
  change 1 ≤ ‖p-q‖^2 at hs
  change 1/2 ≤ v.depth i q at hz
  change ‖p-q‖^2 + 2*(2*v.depth i q*(v.depth i p-v.depth i q)) +
    (2*v.depth i q)^2 < (63/50:ℝ)^2 at hu
  exfalso
  nlinarith [mul_le_mul hd hz (by norm_num) (by linarith)]

theorem drop_step (hw : WeightedKissing) (hy : UnitSet Y) (hp : p ∈ Y)
    (hd : 1/2 ≤ v.depth i p) (he : kappa (Rim.reflected v i) p < 0.01) :
    ∃ a ∈ Y, dist p a < 1.26 ∧ v.depth i a ≤ v.depth i p - 0.05 := by
  obtain ⟨a,ha,hn,h⟩ := descending hw (separated_copies v i) (mem_union_left _ hp)
    he (v.chart i).unit (Flat.mirror (v.chart i).x (v.chart i).n p)
  refine ⟨a,skip_copy v hy hp hd ha hn,by rw [dist_eq_norm];linarith [(mem_filter.mp ha).2],?_⟩
  rw [inner_neg_left,real_inner_comm,show a-p = (a-(v.chart i).x)-(p-(v.chart i).x) by abel,
    inner_sub_left] at h
  unfold Atlas.depth height
  linarith

end Liu.Fold.Align
end
end

/-! ## LayerBottom — Selecting a first-layer site by a linear combination of distance and height -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable (v : Atlas D Y L) 

theorem shallow_exists (hw : WeightedKissing) (hy : UnitSet Y)
    (hb : |v.depth i z| ≤ 20)
    (hl : ∀ a ∈ Y, dist z a ≤ 3000 → kappa (Rim.reflected v i) a < 0.01)
    (hp : p ∈ Rim.reflected v i) (hd : dist z p ≤ 60) :
    ∃ a ∈ Y, dist z a ≤ 3000 ∧ v.depth i a < 1/2 := by
  have h₀ (a) (ha : a ∈ Y) : 0 ≤ v.depth i a := (v.chart i).lower _ (v.contains ha)
  let T := Y.filter fun a => dist z a + 30*v.depth i a ≤ 3000
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have hT : T.Nonempty := by
    rcases mem_union.mp hp with hp|hp
    · exact ⟨_,mem_filter.mpr ⟨hp,by linarith [slope v i p z,dist_comm p z]⟩⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    let a := Flat.mirror (v.chart i).x (v.chart i).n q
    have hh : v.depth i a = -v.depth i q := Rim.flip (v.chart i).unit _ _
    have ht : v.depth i q ≤ 80 := by linarith [slope v i z a]
    have hq' := (mem_filter.mp hq).1
    have he : dist q a = 2*v.depth i q := step_length (v.chart i).unit (h₀ q hq')
    exact ⟨_,mem_filter.mpr ⟨hq',by linarith [dist_triangle z a q,dist_comm a q]⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image T (v.depth i) hT
  obtain ⟨ha',hh⟩ := mem_filter.mp ha
  have hh' : dist z a ≤ 3000 := by linarith [h₀ a ha']
  refine ⟨a,ha',hh',?_⟩
  by_contra! hn
  obtain ⟨b,hb,hd',he⟩ := drop_step v hw hy ha' hn (hl a ha' hh')
  have ht : b ∈ T := mem_filter.mpr ⟨hb,by linarith [dist_triangle z a b]⟩
  linarith [hm b ht]

end Liu.Fold.Align
end
end

/-! ## LayerLow — Six near contacts for each low site from boundary loss -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

variable {r₀ s₀ : ℝ} (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
  (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀)
  (h : Roundness r₀ s₀ K) (hy : UnitSet Y) (ha : 3 ≤ 100*L) (ht : 1 ≤ t)
  (hf : Defect u v (build u v hk hr hrs h hy ha ht) R e B j)
include hf

theorem wall_small (he : e ≤ 0.000000001) (hp : p ∈ Rim.sites v) (hd : dist (point j) p ≤ R) :
    depth (dilate K t) p < e ∧
    area K t (Rim.sites v) p ≤ √3/2 * radius (depth (dilate K t) p)^2 + e := by
  obtain ⟨_,hz,hx⟩ := v.low_boundary (build u v hk hr hrs h hy ha ht) hf.member
    hf.loss.2 (by linarith) hp hd
  refine ⟨hz,?_⟩
  let z := depth (dilate K t) p
  change (if p ∈ Rim.sites v then max 0 (area K t (Rim.sites v) p -
    (√3/2 * W z + 0.0235*(6-((6:ℕ):ℝ)))) else 0) < e at hx
  rw [ite_eq_left hp] at hx
  norm_num [W] at hx
  have hn : 0 ≤ Oler.eta z := by unfold Oler.eta;positivity
  change area K t (Rim.sites v) p ≤ √3/2 * radius z ^ 2 + e
  have hu := hx.2
  linarith [mul_nonneg (Real.sqrt_nonneg 3) hn]

theorem wall_six (he : e ≤ 0.000000001) (hR : R ≤ L/20)
    (hp : p ∈ Rim.sites v) (hd : dist (point j) p ≤ R-5) :
    ∃ T : Finset Space, T ⊆ Rim.sites v ∧ T.card = 6 ∧
      ∀ a ∈ T, a ≠ p ∧ dist a p ≤ 1+3000000*e := by
  have hb := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) Rays.unit_finite)
    (frontier_bound hk (hr.trans hrs) h.choose_spec.2)
  have hw := u.ctl.wall _ hf.boundary
  refine six_lift (layer v hy) hp (by linarith) hb u.closed hw u.large hf.flat.1 hf.flat.2
    he ?_ ?_ (wall_small u v hk hr hrs h hy ha ht hf he hp (by linarith)).2
  · linarith [hw.1,v.large,dist_triangle p (point j) (u.ctl.y j),dist_comm p (point j)]
  intro a hm
  obtain ⟨hm,hz⟩ := mem_filter.mp hm
  exact (wall_small u v hk hr hrs h hy ha ht hf he hm
    (by linarith [dist_comm a p,dist_triangle (point j) p a])).1.le

end Liu.Fold.Align
end
end

/-! ## LayerWall — Controlling window heights on both sides of the reflection -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

theorem along (v : Atlas D Y L) (i : Grid) (p q : Space) :
    ⟪p-q,(v.chart i).n⟫ = v.depth i p - v.depth i q := by
  rw [Atlas.depth,height,height,← inner_sub_left,sub_sub_sub_cancel_right]

theorem original_shallow (v : Atlas D Y L) (hi : i ∈ activeGrid v j)
    (hp : p ∈ Rim.reflected v i) (hh : |v.depth i p| < 1/2) : p ∈ Rim.sites v := by
  rcases mem_union.mp hp with hp|hp
  · exact mem_biUnion.mpr ⟨i,(mem_filter.mp hi).1,mem_filter.mpr ⟨hp,(abs_lt.mp hh).2⟩⟩
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have he : v.depth i (Flat.mirror (v.chart i).x (v.chart i).n q) = -v.depth i q :=
    Rim.flip (v.chart i).unit _ _
  rw [he,abs_neg] at hh
  exact ((abs_lt.mp hh).2.not_ge (mem_filter.mp hq).2).elim

variable {r₀ s₀ : ℝ} (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
  (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀)
  (h : Roundness r₀ s₀ K) (hy : UnitSet Y) (ha : 3 ≤ 100*L) (ht : 1 ≤ t)
  (hf : Defect u v (build u v hk hr hrs h hy ha ht) R e B j)
include hf

variable (hv : Regular v) (hd : ¬ Deep v j) (hi : i ∈ activeGrid v j)
  (he : e ≤ 0.000000001) (hR : R ≤ L/20)
include hv hd hi he

theorem wall_height (hb : -10 ≤ v.depth i (point j)) : |v.depth i (point j)| ≤ 20 := by
  have hh : ∃ k ∈ activeGrid v j, ∃ p, dist p (point j) ≤ 12 ∧ v.depth k p < 1/2 := by
    simpa [Deep] using hd
  obtain ⟨k,hk,p,hp,hq⟩ := hh
  have ht := (abs_le.mp (maps u v hv hf.boundary (by linarith [hf.flat.2]) hd hi hk
    (by simp : dist (point j) (point j) ≤ 50)).1).2
  exact abs_le.mpr ⟨by linarith,by linarith [hf.flat.2,slope v k (point j) p,dist_comm p (point j)]⟩

include hR in
theorem wall_low (hp : p ∈ Rim.sites v) (hp' : dist (point j) p ≤ R) :
    0 ≤ v.depth i p ∧ v.depth i p ≤ 4*e := by
  have hq := sites_sub v hp
  have hh := (wall_small u v hk hr hrs h hy ha ht hf he hp hp').1
  have hx := depth_gap u v hv.toCoherent hf.boundary (by linarith [hf.flat.2])
    (mem_filter.mp hi).2 (all_touch u v hd hi) hq (by linarith [v.large])
  exact ⟨(v.chart i).lower _ (v.contains hq),by linarith [hf.flat.2]⟩

end Liu.Fold.Align
end
end

/-! ## LayerTrace — Preserving the first layer and its neighbors in truncated counterexamples -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

def FirstLayer (X : Finset Space) (z : Space) (δ : ℝ) :=
  ∀ a ∈ X, dist z a ≤ 60 → ∃ p ∈ X, dist z p ≤ 3000 ∧ ∃ n : Space, ‖n‖ = 1 ∧
    ∀ q ∈ X, dist z q ≤ 50000 → |⟪q-p,n⟫| ≤ 0.1 →
      ∃ T : Finset Space, T ⊆ X ∧ T.card = 6 ∧
        ∀ b ∈ T, b ≠ q ∧ dist b q ≤ 1+δ ∧ |⟪b-p,n⟫| ≤ δ

variable {r₀ s₀ : ℝ} (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
  (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀)
  (h : Roundness r₀ s₀ K) (hy : UnitSet Y) (ha : 3 ≤ 100*L) (ht : 1 ≤ t)
  (hf : Defect u v (build u v hk hr hrs h hy ha ht) R e B j)
include hf

variable (hv : Regular v) (hd : ¬ Deep v j) (hi : i ∈ activeGrid v j)
  (he : e ≤ 0.000000001) (hR : R ≤ L/20)
include hv hd hi he

include hR in
theorem trace_layer (hw : WeightedKissing) (hr' : 60005 ≤ R)
    (hb : -10 ≤ v.depth i (point j)) (hs : 3000000*e ≤ δ)
    (hsub : X ⊆ Rim.reflected v i)
    (hc : ∀ a ∈ Rim.reflected v i, dist (point j) a ≤ 60000 → a ∈ X) :
    FirstLayer X (point j) δ := by
  intro a ha' haz
  have hl (a) (ha : a ∈ Y) (h₁ : dist (point j) a ≤ 3000) :
      kappa (Rim.reflected v i) a < 0.01 :=
    (hf.contact i (mem_filter.mp hi).1 (mem_filter.mp hi).2 a ha (by linarith)).trans_le
      (by linarith)
  obtain ⟨p,hp,hz,hp'⟩ := shallow_exists v hw hy
    (wall_height u v hk hr hrs h hy ha ht hf hv hd hi he hb) hl (hsub ha') haz
  have hp₀ : p ∈ Rim.sites v := mem_biUnion.mpr
    ⟨i,(mem_filter.mp hi).1,mem_filter.mpr ⟨hp,hp'⟩⟩
  have hl' := wall_low u v hk hr hrs h hy ha ht hf hv hd hi he hR hp₀ (by linarith)
  refine ⟨p,hc _ (mem_union_left _ hp) (by linarith),hz,(v.chart i).n,(v.chart i).unit,?_⟩
  intro q hq hq' hflat
  rw [along] at hflat
  obtain ⟨h₁,h₂⟩ := abs_le.mp hflat
  have hq₀ := original_shallow v hi (hsub hq) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨T,hT,ht',hT'⟩ := wall_six u v hk hr hrs h hy ha ht hf he hR hq₀ (by linarith)
  have hb' (b) (h : b ∈ T) : dist (point j) b ≤ 60000 := by
    linarith [(hT' b h).2,dist_triangle (point j) q b,dist_comm q b]
  refine ⟨T,fun b hh => hc b (mem_union_left _ (sites_sub v (hT hh))) (hb' b hh),ht',?_⟩
  intro b hh
  obtain ⟨hn,ht'⟩ := hT' b hh
  refine ⟨hn,by linarith,?_⟩
  have hg := wall_low u v hk hr hrs h hy ha ht hf hv hd hi he hR (hT hh)
    (by linarith [hb' b hh])
  rw [along]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Liu.Fold.Align
end
end
