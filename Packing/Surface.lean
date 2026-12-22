module

public import Packing.Endpoint
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Oler.PatchUpper

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise RealInnerProductSpace Topology

/-! ## Voronoi — Truncated Voronoi volumes in Section 12.2 by subtracting caps from a ball of radius 0.6 -/
namespace Liu.Link.Cells
open Oler Oler.Local MeasureTheory Real Metric Finset Edge Slicing Rays

def cut (p q : Space) := closedBall p 0.6 ∩ {x | dist x q < dist x p}
def cap (d : ℝ) := closedBall (0:Space) 0.6 ∩ {x | dist x (loc (d,0)) < dist x 0}

theorem align (p q : Space) :
    volume.real (cut p q) = volume.real (cap ‖p-q‖) := by
  let v := loc (‖p-q‖,0)
  let g := (ℝ ∙ (v-(q-p)))ᗮ.reflection
  have hg : g v = q-p := Submodule.reflection_sub
    (show ‖v‖ = ‖q-p‖ by rw [show ‖v‖ = ‖p-q‖ from axis_norm (norm_nonneg _),norm_sub_rev])
  let f := fun x => g x+p
  have hf : MeasurePreserving f volume volume :=
    (measurePreserving_add_right volume p).comp g.measurePreserving
  have hm : MeasurableSet (cut p q) :=
    measurableSet_closedBall.inter (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have he (x : Space) : dist (g x+p) q = dist x v := by
    rw [dist_eq_norm,show g x+p-q = g x-g v by rw [hg]; abel,
      ← map_sub,g.norm_map,dist_eq_norm]
  rw [← hf.measureReal_preimage hm.nullMeasurableSet]
  congr 1
  ext x
  simp only [cut,Set.mem_preimage,Set.mem_inter_iff,mem_closedBall,Set.mem_ofPred_eq,
    f,he,dist_add_self_left,cap,dist_zero_right,v,g.norm_map]

theorem cap_slice {d : ℝ} (hd : 1 ≤ d) {x : ℝ} {y : Plane} (hy : y ∈ slice (cap d) x) :
    d/2 ≤ x ∧ x ≤ 0.6 := by
  obtain ⟨h,h'⟩ := hy
  rw [mem_closedBall,dist_zero_right] at h
  change dist (loc (x,y)) (loc (d,0)) < dist (loc (x,y)) 0 at h'
  rw [dist_zero_right,dist_eq_norm] at h'
  have hs := loc_sq (x,y) (d,0)
  simp only [d2,sub_zero] at hs
  have he := loc_norm x y
  constructor
  · apply (mul_le_mul_iff_right₀ (show 0 < d by linarith)).mp
    nlinarith [norm_nonneg (loc (x,y) - loc (d,0))]
  · nlinarith [sq_nonneg ‖y‖,pow_le_pow_left₀ (norm_nonneg _) h 2]

theorem cap_bound {d : ℝ} (hd : 1 ≤ d) :
    volume.real (cap d) ≤ π/3*(0.1^2*1.7)*kiss d := by
  have hm : MeasurableSet (cap d) :=
    measurableSet_closedBall.inter (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  obtain ⟨hi,he⟩ := integrate hm
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.inter_subset_left))
  have out (x : ℝ) (hx : x ∉ Set.Icc (d/2) 0.6) : area (cap d) x = 0 := by
    have hh : slice (cap d) x = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun _ h => hx (cap_slice hd h))
    rw [area,hh,measureReal_empty]
  rw [← he,← setIntegral_eq_integral_of_forall_compl_eq_zero out]
  rcases le_or_gt (d/2) 0.6 with h | h
  · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
    have hp := intervalIntegral.integral_mono_on h hi.intervalIntegrable
      ((show Continuous (fun x : ℝ => π*(0.6^2-(x-0)^2)) by fun_prop).intervalIntegrable _ _)
    have hw : ∀ x ∈ Set.Icc (d/2) 0.6, area (cap d) x ≤ π*(0.6^2-(x-0)^2) := by
      intro x hx
      have hs : slice (cap d) x ⊆ closedBall (0:Plane) (√(0.6^2-(x-0)^2)) := by
        intro y hy
        apply section_closed (0,0) 0.6 x
        change loc (x,y) ∈ closedBall (loc (0,0)) 0.6
        rw [loc_zero]; exact hy.1
      have hu := measureReal_mono (μ := volume) hs measure_closedBall_lt_top.ne
      rw [closed_disk,max_eq_left (by nlinarith [hx.1,hx.2] : 0 ≤ (0.6:ℝ)^2-(x-0)^2)] at hu
      exact hu
    specialize hp hw
    rw [Tube.cap_integral] at hp
    apply hp.trans
    have hk : kiss d = (1.26-d)/0.26 := by
      rw [kiss,max_eq_right (by linarith)]
      norm_num
    rw [hk]
    have h₁ := mul_nonneg (show 0 ≤ d-1 by linarith)
      (show 0 ≤ 1.2-d by linarith)
    have h₂ := mul_nonneg h₁ (show 0 ≤ d+2.2 by linarith)
    have h₃ : 0.6^2*(0.6-d/2)-((0.6-0)^3-(d/2-0)^3)/3 ≤
        (1:ℝ)/3*(0.1^2*1.7)*((1.26-d)/0.26) := by
      norm_num at h₂ ⊢
      linarith only [h₂,hd]
    linarith only [mul_le_mul_of_nonneg_left h₃ pi_pos.le]
  · rw [Set.Icc_eq_empty_of_lt h,setIntegral_empty]
    exact mul_nonneg (by positivity) (kiss_nonneg _)

def cell (X : Finset Space) (p : Space) :=
  closedBall p R ∩ {x | ∀ q ∈ X, dist x p ≤ dist x q}

theorem cell_compact (X : Finset Space) (p : Space) : IsCompact (cell X p) := by
  refine (isCompact_closedBall p R).inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

theorem cell_convex (X : Finset Space) (p : Space) : Convex ℝ (cell X p) := by
  refine (convex_closedBall _ _).inter ?_
  intro x hx y hy a b ha hb hs q hq
  have comp (w : Space) : dist w p ≤ dist w q ↔
      2*⟪w,q⟫ - 2*⟪w,p⟫ ≤ ‖q‖^2-‖p‖^2 := by
    rw [dist_eq_norm,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_real,norm_sub_sq_real]
    constructor <;> intro <;> linarith
  rw [comp,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left ((comp x).mp (hx q hq)) ha,
    mul_le_mul_of_nonneg_left ((comp y).mp (hy q hq)) hb,
    congrArg (fun t => t*(‖q‖^2-‖p‖^2)) hs]

theorem volume_cell {X : Finset Space} (hx : UnitSet X) (hw : WeightedKissing)
    {p : Space} (hp : p ∈ X) : 0.22*π ≤ volume.real (cell X p) := by
  let U := ⋃ q ∈ X.erase p, cut p q
  have hU : U ⊆ closedBall p 0.6 := Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
  have cover : closedBall p 0.6 ⊆ cell X p ∪ U := by
    intro x hx'
    by_cases h : x ∈ U
    · exact Or.inr h
    refine Or.inl ⟨closedBall_subset_closedBall
      (show 0.6 ≤ R by unfold R; linarith [rho_bounds.1]) hx',?_⟩
    intro q hq
    by_cases e : q=p
    · simp [e]
    exact le_of_not_gt (fun hu => h (Set.mem_iUnion₂.mpr
      ⟨q,mem_erase.mpr ⟨e,hq⟩,hx',hu⟩))
  have hf : volume (cell X p ∪ U) ≠ ⊤ :=
    measure_union_ne_top (cell_compact _ _).measure_lt_top.ne
      (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hU))
  have hb := (measureReal_mono (μ := volume) cover hf).trans (measureReal_union_le _ _)
  rw [ball_volume p (by norm_num : (0:ℝ) ≤ 0.6)] at hb
  have hu : volume.real U ≤ π/3*(0.1^2*1.7)*12 := by
    refine (measureReal_biUnion_finset_le (X.erase p) (cut p)).trans ?_
    have hk : ∑ q ∈ X.erase p, value p q ≤ 12 := sub_nonneg.mp (hw X hx p hp)
    apply le_trans _ (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ π/3*(0.1^2*1.7)))
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    rw [align]
    apply cap_bound
    rw [← sq_le_sq₀ zero_le_one (norm_nonneg _),one_pow]
    exact hx hp (mem_of_mem_erase hq) (mem_erase.mp hq).1.symm
  linarith

end Liu.Link.Cells

/-!
## Unions — Boundary allocation for two layers of truncated cells

Only the radius-R spheres at deep sites can enter both interface estimates.
-/
namespace Liu.Link.Cells
open Oler Oler.Local MeasureTheory Real Metric Finset
variable {X : Finset Space} {I J : Finset (Fin X.card)}

def group (I : Finset (Fin X.card)) := ⋃ i ∈ I, cell X (site X i)
def patch (X : Finset Space) (i : Fin X.card) :=
  cell X (site X i) ∩ sphere (site X i) R

def patches (X : Finset Space) := ⋃ i ∈ deep X, patch X i

theorem group_compact (I : Finset (Fin X.card)) : IsCompact (group I) :=
  I.isCompact_biUnion (fun _ _ => cell_compact ..)

theorem group_union (I J : Finset (Fin X.card)) :
    group (I ∪ J) = group I ∪ group J := by
  ext x
  simp only [group,Set.mem_iUnion,mem_union,Set.mem_union]
  aesop

theorem singleton_sub {i : Fin X.card} (hi : i ∈ I) : cell X (site X i) ⊆ group I :=
  fun _ h => Set.mem_iUnion₂.mpr ⟨i,hi,h⟩

theorem cell_body (hx : UnitSet X) {p : Space} (hp : p ∈ X) : Body (cell X p) := by
  refine ⟨cell_compact ..,cell_convex ..,p,mem_interior_iff_mem_nhds.mpr ?_⟩
  refine Metric.mem_nhds_iff.mpr ⟨1/2,by norm_num,?_⟩
  intro x hx'
  have hl := mem_ball.mp hx'
  refine ⟨mem_closedBall.mpr (by unfold R; linarith [rho_bounds.1]),?_⟩
  intro q hq
  by_cases h : p=q
  · rw [h]
  have hd : 1 ≤ dist p q := by
    rw [dist_eq_norm,← sq_le_sq₀ zero_le_one (norm_nonneg _),one_pow]
    exact hx hp hq h
  linarith [dist_triangle p x q,dist_comm x p]

theorem disjoint_volume {i j : Fin X.card} (hne : i ≠ j) :
    AEDisjoint volume (cell X (site X i)) (cell X (site X j)) := by
  have hp := Lens.distinct hne
  apply measure_mono_null _ (volume.addHaar_affineSubspace
    (AffineSubspace.perpBisector (site X i) (site X j))
    (fun h => hp (AffineSubspace.perpBisector_eq_top.mp h)))
  intro x hx
  exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr
    (le_antisymm (hx.1.2 _ (site_mem j)) (hx.2.2 _ (site_mem i)))

theorem group_volume (hx : UnitSet X) (hw : WeightedKissing) (I : Finset (Fin X.card)) :
    I.card*(0.22*π) ≤ volume.real (group I) := by
  rw [group,measureReal_biUnion_finset₀ (fun _ _ _ _ h => disjoint_volume h)
    (fun _ _ => (cell_compact _ _).measurableSet.nullMeasurableSet)
    (fun _ _ => (cell_compact _ _).measure_lt_top.ne)]
  simpa using sum_le_sum (s := I) (fun i _ => volume_cell hx hw (site_mem i))

theorem disjoint_inner (hx : UnitSet X) (h : Disjoint I J) :
    Disjoint (group I) (interior (group J)) := by
  apply Set.disjoint_left.mpr
  intro x hxI hxJ
  obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp hxI
  have ht : x ∈ closure (interior (cell X (site X i))) := by
    rw [(cell_convex _ _).closure_interior_eq_closure_of_nonempty_interior
      (cell_body hx (site_mem i)).2.2]
    exact subset_closure hxi
  have hd : interior (group J) ∩ interior (cell X (site X i)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hp := (isOpen_interior.inter isOpen_interior).measure_pos volume
      (show (interior (group J) ∩ interior (cell X (site X i))).Nonempty from ⟨y,hy⟩)
    have hu : volume (group J ∩ cell X (site X i)) = 0 := by
      rw [group,Set.iUnion_inter]
      apply measure_iUnion_null
      intro j
      rw [Set.iUnion_inter]
      apply measure_iUnion_null
      intro hj
      exact disjoint_volume (show j ≠ i from fun e => disjoint_left.mp h hi (e ▸ hj))
    exact hp.ne' (measure_mono_null (Set.inter_subset_inter interior_subset interior_subset) hu)
  have hh := isOpen_interior.inter_closure
    (show x ∈ interior (group J) ∩ closure (interior (cell X (site X i))) from ⟨hxJ,ht⟩)
  simp [hd] at hh

theorem frontier_group (I : Finset (Fin X.card)) :
    frontier (group I) ⊆ ⋃ i ∈ I, frontier (cell X (site X i)) := by
  intro x hx
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp ((group_compact I).isClosed.frontier_subset hx)
  exact Set.mem_iUnion₂.mpr ⟨i,hi,subset_closure h,fun hu => hx.2 (interior_mono (singleton_sub hi) hu)⟩

theorem near_interior {i : Fin X.card} (hi : i ∈ deep X) {x : Space}
    (hr : dist x (site X i) < R) :
    x ∈ interior (group (deep X ∪ near X)) := by
  let ε := (R-dist x (site X i))/2
  have hε : 0 < ε := by unfold ε; linarith
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨ε,hε,?_⟩
  intro y hy
  have hdist : dist y (site X i) < R := by
    have hv := mem_ball.mp hy
    unfold ε at hv
    linarith [dist_triangle y x (site X i)]
  obtain ⟨q,hq,hmin⟩ := X.exists_min_image (dist y) ⟨_,site_mem i⟩
  let j := X.equivFin ⟨q,hq⟩
  have hj : site X j = q := by simp [site,j]
  have hq' : dist y q < R := (hmin _ (site_mem i)).trans_lt hdist
  have hmem : j ∈ deep X ∪ near X := by
    by_cases h : j ∈ deep X
    · exact mem_union_left _ h
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h,i,hi,?_⟩)
    rw [hj]
    linarith [dist_triangle q y (site X i),dist_comm y q]
  apply singleton_sub hmem
  rw [hj]
  exact ⟨mem_closedBall.mpr hq'.le,hmin⟩

theorem layers (hx : UnitSet X) :
    frontier (group (deep X)) ⊆ patches X ∪ (frontier (group (near X)) ∩ group (deep X)) ∧
    frontier (group (deep X ∪ near X)) ⊆ patches X ∪ (frontier (group (near X)) \ group (deep X)) := by
  let G := group (deep X)
  let H := group (near X)
  have dis : Disjoint (deep X) (near X) :=
    disjoint_left.mpr (fun _ hi hj => (mem_filter.mp hj).2.1 hi)
  have outward : ∀ x ∈ G, x ∉ patches X → x ∈ interior (G ∪ H) := by
    intro x hg hn
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hg
    have hl : dist x (site X i) < R := lt_of_le_of_ne (mem_closedBall.mp h.1)
      (fun e => hn (Set.mem_iUnion₂.mpr ⟨i,hi,h,mem_sphere.mpr e⟩))
    rw [← group_union]
    exact near_interior hi hl
  rw [group_union]
  constructor
  · intro x hf
    have hg := (group_compact _).isClosed.frontier_subset hf
    by_cases h : x ∈ patches X
    · exact Or.inl h
    have hh : x ∈ H := by
      by_contra hn
      have hn' := (group_compact (near X)).isClosed.isOpen_compl.mem_nhds hn
      apply hf.2
      apply mem_interior_iff_mem_nhds.mpr
      refine Filter.mem_of_superset (Filter.inter_mem
        (mem_interior_iff_mem_nhds.mp (outward x hg h)) hn') ?_
      exact fun y hy => hy.1.resolve_right hy.2
    exact Or.inr ⟨⟨subset_closure hh,Set.disjoint_left.mp (disjoint_inner hx dis) hg⟩,hg⟩
  · intro x hf
    by_cases h : x ∈ patches X
    · exact Or.inl h
    have hn : x ∉ G := fun hg => hf.2 (outward x hg h)
    have hh := ((group_compact (deep X)).isClosed.union
      (group_compact (near X)).isClosed).frontier_subset hf
    exact Or.inr ⟨⟨subset_closure (hh.resolve_left hn),
      fun e => hf.2 (interior_mono Set.subset_union_right e)⟩,hn⟩

end Liu.Link.Cells

/-!
## Surface — Two-layer surface area estimate in Section 12.2

Use the normalization π/4 times Mathlib's two-dimensional Hausdorff measure.
-/
namespace Liu.Link.Cells
open Oler Oler.Local MeasureTheory Real Metric Finset

def H : Measure Space := μH[2]
def area (A : Set Space) := π/4 * H.real A
def exposedArea (X : Finset Space) (i : Fin X.card) := area (patch X i)
def Iso : Prop := ∀ K : Set Space, IsCompact K → H (frontier K) ≠ ⊤ →
  36*π*(volume.real K)^2 ≤ (area (frontier K))^3
theorem unit_area : H.real Rays.unit ≤ 16 := by
  rw [H,Power.sphere_exact (Set.Subset.refl _),Rays.unit_mass,mul_one]

variable {X : Finset Space}

theorem area_nonneg (A : Set Space) : 0 ≤ area A :=
  mul_nonneg (by positivity) measureReal_nonneg

theorem cell_bound (hx : UnitSet X) (i : Fin X.card) :
    H (frontier (cell X (site X i))) ≤ ENNReal.ofReal R ^ 2 * H Rays.unit := by
  have hr : 0 < R := by unfold R; linarith [rho_bounds.1]
  have sub : frontier (cell X (site X i)) ⊆ closedBall (site X i) R :=
    fun _ h => ((cell_compact _ _).isClosed.frontier_subset h).1
  exact (measure_mono (Set.subset_inter sub (Set.Subset.refl _))).trans
    (patch_cover (cell_body hx (site_mem i)) _ hr)

theorem finR : ENNReal.ofReal R ^ 2 * H Rays.unit ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) Rays.unit_finite

theorem group_finite (hx : UnitSet X) (I : Finset (Fin X.card)) : H (frontier (group I)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (frontier_group I))
  exact (measure_biUnion_lt_top I.finite_toSet
    (fun i _ => lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top finR (cell_bound hx i)))).ne

theorem patches_finite (X : Finset Space) : H (patches X) ≠ ⊤ := by
  have hr : 0 < R := by unfold R; linarith [rho_bounds.1]
  exact (measure_biUnion_lt_top (deep X).finite_toSet (fun i _ =>
    lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (Rays.sphere_finite (site X i) hr)
      (measure_mono Set.inter_subset_right)))).ne

theorem upper (hx : UnitSet X) (I : Finset (Fin X.card)) :
    area (frontier (group I)) ≤ 2*π*I.card := by
  have hh : H (⋃ i ∈ I, frontier (cell X (site X i))) ≠ ⊤ :=
    (measure_biUnion_lt_top I.finite_toSet
      (fun i _ => lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top finR (cell_bound hx i)))).ne
  have he := (measureReal_mono (μ := H) (frontier_group I) hh).trans
    (measureReal_biUnion_finset_le I _)
  have h₁ (i : Fin X.card) : H.real (frontier (cell X (site X i))) ≤ 8 := by
    have ht := ENNReal.toReal_mono finR (cell_bound hx i)
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal
      (show 0 ≤ R by unfold R; linarith [rho_bounds.1]),R_sq] at ht
    change (H _).toReal ≤ 1/2*H.real Rays.unit at ht
    have hu := unit_area
    rw [measureReal_def]
    linarith only [ht,hu]
  have hh' := he.trans (sum_le_sum fun i _ => h₁ i)
  rw [sum_const,nsmul_eq_mul] at hh'
  unfold area
  linarith only [mul_le_mul_of_nonneg_left hh' pi_pos.le]

theorem lower (hx : UnitSet X) (hw : WeightedKissing) (iso : Iso)
    (I : Finset (Fin X.card)) (hj : (deep X).card ≤ I.card) :
    1.2*π*(B.s (deep X).card)^2 ≤ area (frontier (group I)) := by
  have hv : ((deep X).card:ℝ)*(0.22*π) ≤ volume.real (group I) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)).trans (group_volume hx hw I)
  have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv 2)
    (by positivity : 0 ≤ 36*π)).trans (iso _ (group_compact I) (group_finite hx I))
  have hs : (B.s (deep X).card)^3 = ((deep X).card:ℝ) := (B.cubeRoot_spec (by positivity)).2
  apply (pow_le_pow_iff_left₀ (by positivity) (area_nonneg _) (by decide : 3 ≠ 0)).mp
  refine le_trans ?_ he
  rw [← hs]
  linarith only [show 0 ≤ π^3*(B.s (deep X).card)^6 by positivity]

theorem double_upper (hx : UnitSet X) :
    area (frontier (group (deep X))) + area (frontier (group (deep X ∪ near X))) ≤
      2*(∑ i ∈ deep X,exposedArea X i) + area (frontier (group (near X))) := by
  let F := frontier (group (near X))
  have hf : H F ≠ ⊤ := group_finite hx _
  have h₁ := (measureReal_mono (μ := H) (layers hx).1 (measure_union_ne_top
    (patches_finite _) (ne_top_of_le_ne_top hf (measure_mono Set.inter_subset_left)))).trans
    (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ := H) (layers hx).2 (measure_union_ne_top
    (patches_finite _) (ne_top_of_le_ne_top hf (measure_mono Set.sdiff_subset)))).trans
    (measureReal_union_le _ _)
  have he := measureReal_inter_add_sdiff (μ := H) (s := F)
    (group_compact (deep X)).measurableSet hf
  have hp : H.real (patches X) ≤ ∑ i ∈ deep X,H.real (patch X i) :=
    measureReal_biUnion_finset_le _ _
  have h₃ : H.real (frontier (group (deep X))) + H.real (frontier (group (deep X ∪ near X))) ≤
      2*(∑ i ∈ deep X,H.real (patch X i)) + H.real F := by
    unfold F at *
    linarith only [h₁,h₂,he,hp]
  simp only [area,exposedArea,← mul_sum]
  unfold F at h₃
  linarith only [mul_le_mul_of_nonneg_left h₃ pi_pos.le]

theorem surface_bound (hx : UnitSet X) (hw : WeightedKissing) (iso : Iso) :
    1.2*(B.s (deep X).card)^2 ≤ ((near X).card:ℝ) + (∑ i ∈ deep X, exposedArea X i)/π := by
  have h₁ := lower hx hw iso (deep X) le_rfl
  have h₂ := lower hx hw iso (deep X ∪ near X) (card_le_card subset_union_left)
  have h₃ := double_upper hx
  have h₄ := upper hx (near X)
  rw [← sub_le_iff_le_add',le_div_iff₀ pi_pos]
  linarith only [h₁,h₂,h₃,h₄]

end Liu.Link.Cells
