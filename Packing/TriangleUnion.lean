module

public import Kepler.Geom.SolidAngle
public import Kepler.Text.Packing.Ox3q1h.CoreDefs
public import Kepler.Text.Local.QuadDirect.QuadGeom
public import Kepler.Nli.Engines.LpCompact.BridgesBase
public import Packing.FinalCriterion
public import Packing.Applications

/-! ## TriangleArea — The bound of 0.44 per triangle via the Kepler library's Euler formula and positive cone volumes -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical RealInnerProductSpace
namespace Liu.Link.Triangle
open Oler MeasureTheory Real Metric Kepler.Geom Kepler.Text
open Kepler.Nli.Engines.LpCompact
variable {a b c : Space} {x y z : ℝ}

def Band (x : ℝ) := 0.374 ≤ x ∧ x ≤ 0.578
def determinant (x y z : ℝ) := 1-x^2-y^2-z^2+2*x*y*z

theorem det_min (hx : Band x) (hy : Band y) (hz : Band z) :
    0.383 ≤ determinant x y z := by
  have step {a b c : ℝ} (ha : Band a) (hb : Band b) (hc : Band c) :
      determinant 0.578 b c ≤ determinant a b c := by
    have h : b*c ≤ 0.578*0.578 :=
      mul_le_mul hb.2 hc.2 (by linarith [hc.1]) (by norm_num)
    unfold determinant
    linarith only [mul_nonneg (sub_nonneg.mpr ha.2)
      (show 0 ≤ 0.578+a-2*b*c by linarith [ha.1])]
  have h : Band 0.578 := by unfold Band; norm_num
  have h₁ := step hx hy hz
  have h₂ := step hy h hz
  have h₃ := step hz h h
  unfold determinant at *
  linarith only [h₁,h₂,h₃]

theorem lower_angle (hx : Band x) (hy : Band y) (hz : Band z) :
    0.44 < arctan (√(4*determinant x y z) * (2*(1+x+y+z))⁻¹)*2 := by
  have hh : 0.22 < arctan 0.226 := by
    have ht : tan 0.22 < 0.226 := by
      have hc : 1 - (0.22:ℝ)^2/2 ≤ cos 0.22 := one_sub_sq_div_two_le_cos
      rw [tan_eq_sin_div_cos,div_lt_iff₀ (by linarith : 0 < cos 0.22)]
      linarith [sin_le (by norm_num : (0:ℝ) ≤ 0.22)]
    have := arctan_strictMono ht
    rwa [arctan_tan (by linarith [pi_gt_three]) (by linarith [pi_gt_three])] at this
  have h : 0.226 ≤ √(4*determinant x y z) * (2*(1+x+y+z))⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by linarith [hx.1,hy.1,hz.1] : 0 < 2*(1+x+y+z))]
    apply le_trans (b := 1.236) (by linarith [hx.2,hy.2,hz.2])
    rw [le_sqrt (by norm_num) (by linarith [det_min hx hy hz])]
    linarith [det_min hx hy hz]
  linarith only [hh,arctan_strictMono.monotone h]

theorem length (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    dist a b * dist a b = 2-2*⟪a,b⟫ := by
  rw [dist_eq_norm,← pow_two,norm_sub_sq_real,ha,hb];ring

theorem noncollinear (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : Band ⟪a,b⟫) :
    ¬ Collinear3 0 a b := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  intro hc
  obtain ⟨k,hk⟩ := (collinear3_iff_smul hn).mp hc
  simp only [sub_zero] at hk
  rw [hk,norm_smul,ha,Real.norm_eq_abs,mul_one] at hb
  rw [hk,real_inner_smul_right,real_inner_self_eq_norm_sq,ha] at h
  rw [abs_of_nonneg (by linarith [h.1] : 0 ≤ k)] at hb
  linarith [h.2]
theorem Band.flip (h : Band ⟪a,b⟫) : Band ⟪b,a⟫ := by rw [real_inner_comm]; exact h

theorem ups (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : Band ⟪a,b⟫) :
    0 < upsX (1*1) (1*1) (dist a b * dist a b) := by
  rw [length ha hb,upsX]
  nlinarith [h.1,h.2]

theorem solid (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hx : Band ⟪b,c⟫) (hy : Band ⟪a,c⟫) (hz : Band ⟪a,b⟫) :
    ¬ Kepler.Geom.Coplanar ({0,a,b,c} : Set V3) ∧
    0.44 < dihV 0 a b c + dihV 0 b c a + dihV 0 c a b - π := by
  have hd : deltaY 1 1 1 (dist b c) (dist a c) (dist a b) =
      4*determinant ⟪b,c⟫ ⟪a,c⟫ ⟪a,b⟫ := by
    rw [deltaY,length ha hb,length hb hc,length ha hc,deltaX,determinant]
    ring
  have he : twoEulerAY 1 1 1 (dist b c) (dist a c) (dist a b) =
      2*(1+⟪b,c⟫+⟪a,c⟫+⟪a,b⟫) := by
    rw [twoEulerAY,length ha hb,length hb hc,length ha hc]
    ring
  have hd' : 0 < deltaY 1 1 1 (dist b c) (dist a c) (dist a b) := by
    linarith only [hd,det_min hx hy hz]
  constructor
  · rw [coplanar_delta_y,dist_zero_left,dist_zero_left,dist_zero_left,ha,hb,hc]
    exact hd'
  have hs := solY_eq_two_arctan_eulerA 1 1 1 (dist b c) (dist a c) (dist a b)
    one_pos one_pos one_pos (ups ha hb hz) (ups hb hc hx) (ups ha hc hy)
    (by linarith only [he,hx.1,hy.1,hz.1]) hd'
  have hsol : 0.44 < solY 1 1 1 (dist b c) (dist a c) (dist a b) := by
    rw [hs,he,hd]
    exact lower_angle hx hy hz
  have n {t : Space} (ht : ‖t‖ = 1) : t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [ht]; norm_num)
  rw [Kepler.Text.Local.QuadDirect.dihV_eq_dihY (n ha) (noncollinear ha hb hz)
      (noncollinear ha hc hy),
    Kepler.Text.Local.QuadDirect.dihV_eq_dihY (n hb) (noncollinear hb hc hx)
      (noncollinear hb ha hz.flip),
    Kepler.Text.Local.QuadDirect.dihV_eq_dihY (n hc) (noncollinear hc ha hy.flip)
      (noncollinear hc hb hx.flip),ha,hb,hc,dist_comm c a,dist_comm b a,dist_comm c b]
  exact hsol

def cone (a b c : Space) := ball (0:Space) 1 ∩ affGt {0} {a,b,c}

/-- Solid angle equals three times the volume of the cone inside the unit ball. -/
theorem volume_lower (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hx : Band ⟪b,c⟫) (hy : Band ⟪a,c⟫) (hz : Band ⟪a,b⟫) :
    0.44 < 3*volume.real (cone a b c) := by
  obtain ⟨hn,hs⟩ := solid ha hb hc hx hy hz
  rw [cone,measureReal_def,volume_solid_triangle zero_lt_one hn,one_pow,mul_one,
    ENNReal.toReal_ofReal (by linarith)]
  linarith

end Liu.Link.Triangle
end
end

/-! ## Crowded — Failure of (9.2) forces total solid angle greater than 4.4 -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical RealInnerProductSpace
namespace Liu.Link.Triangle
open Oler Oler.Local Graph HullGraph MeasureTheory Real Finset
variable {X T F : Finset Space} {p i j : Space}

theorem upper_pair (hx : UnitSet X) (hp : p ∈ X)
    (ht : T ⊆ weighted X p) (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T)
    (hi : i ∈ T) (hj : j ∈ T) (hne : j ≠ i) : ⟪ray p i,ray p j⟫ ≤ 0.578 := by
  let d := fun q : Space => ‖q-p‖-1
  have hd (q) (hq : q ∈ T) : 0 ≤ d q := sub_nonneg.mpr (lengths hx hp (ht hq)).1
  have he : (∑ q ∈ T, d q) = 0.26*((T.card:ℝ)-Graph.weight p T) := by
    have h : (T.card:ℝ) = ∑ _ ∈ T, (1:ℝ) := by simp
    rw [Graph.weight,h,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have hq' := (lengths hx hp (ht hq)).2
    unfold d kiss
    rw [max_eq_right (by linarith)]; ring
  have hs : ({i,j} : Finset Space) ⊆ T := by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨hi,hj⟩
  have hl := sum_le_sum_of_subset_of_nonneg (f := d) hs (fun q h _ => hd q h)
  rw [sum_pair hne.symm,he] at hl
  unfold d at hl
  linarith only [hl,hm,length_sum hx hp (ht hi) (ht hj) hne.symm]

theorem adjacent_bound (hx : UnitSet X) (hp : p ∈ X)
    (ht : T ⊆ weighted X p) (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T)
    (hi : i ∈ T) (hj : j ∈ linked p T i) : Band ⟪ray p i,ray p j⟫ := by
  obtain ⟨hj,ha⟩ := mem_filter.mp hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact ⟨cos68.le.trans ha,upper_pair hx hp ht hm hi hj hne⟩

theorem full_adjacent {α : Type} {i j : α} {F : Finset α} {N : α → Finset α} (hne : ∀ i ∈ F, i ∉ N i)
    (hc : F.card = 3) (hb : Frame.boundary N F = 6)
    (hi : i ∈ F) (hj : j ∈ F) (hh : i ≠ j) : j ∈ N i := by
  let w := fun a => (N a).filter (· ∈ F)
  have hs (a) (ha : a ∈ F) : w a ⊆ F.erase a :=
    subset_erase.mpr ⟨fun _ h => (mem_filter.mp h).2,
      fun h => (hne a ha) (mem_filter.mp h).1⟩
  have ht (a) (ha : a ∈ F) : (w a).card ≤ 2 := by
    apply (card_le_card (hs a ha)).trans
    rw [card_erase_of_mem ha,hc]
  have he : w i = F.erase i := by
    apply eq_of_subset_of_card_le (hs i hi)
    rw [card_erase_of_mem hi,hc]
    by_contra! h
    have hh' : (∑ a ∈ F, (w a).card) < ∑ _ ∈ F, 2 :=
      sum_lt_sum ht ⟨i,hi,h⟩
    change (∑ a ∈ F, (w a).card) = 6 at hb
    rw [hb,sum_const,smul_eq_mul,hc] at hh'
    omega
  have hj' : j ∈ w i := he.symm ▸ mem_erase.mpr ⟨hh.symm,hj⟩
  exact (mem_filter.mp hj').1

abbrev Diagram (p : Space) (T : Finset Space) :=
  Frame T (project T p).range (linked p T)

def sector (p : Space) (F : Finset Space) :=
  Kepler.Geom.affGt {0} ((ray p) '' (F : Set Space)) ∩ Metric.ball (0:Space) 1

def area (p : Space) (F : Finset Space) := 3*volume.real (sector p F)

theorem full_lower (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T)
    (hF : F ∈ D.full) : 0.44 < area p F := by
  obtain ⟨hh,hc,hb⟩ := mem_filter.mp hF
  have hs := (D.face_info hh).1
  have had := fun {i j} (hi : i ∈ F) (hj : j ∈ F) (hne : i ≠ j) =>
    adjacent_bound hx hp ht hm (hs hi)
      (full_adjacent (N := linked p T) (fun i hi h => D.ne _ (hs hi) _ h rfl) hc hb hi hj hne)
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hc
  have hi : i ∈ ({i,j,k} : Finset Space) := by simp
  have hj : j ∈ ({i,j,k} : Finset Space) := by simp
  have hk : k ∈ ({i,j,k} : Finset Space) := by simp
  have h := volume_lower (ray_unit (ht (hs hi))) (ray_unit (ht (hs hj))) (ray_unit (ht (hs hk)))
    (had hj hk hjk) (had hi hk hik) (had hi hj hij)
  simpa only [area,sector,coe_insert,coe_singleton,Set.image_insert_eq,Set.image_singleton,
    Set.inter_comm,cone] using h

theorem crowded_lower (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T)
    (hk : 9 ≤ T.card) (he : 2*(3*(T.card:ℝ)-9) < totalDegree p T) :
    (∀ F ∈ D.faces, F.card ≤ 5) ∧ 4.4 < ∑ F ∈ D.full, area p F := by
  have hr (i) (_hi : i ∈ T) (j) (_hj : j ∈ T) (h : j ∈ linked p T i) :
      i ∈ linked p T j := by
    obtain ⟨hm,hh⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hm).1.symm,_hi⟩,?_⟩
    unfold Graph.adjacent
    rw [real_inner_comm]
    exact hh
  have he' : 6*T.card < (∑ i ∈ T, (linked p T i).card)+18 := by
    have hh : 6*(T.card:ℝ) < totalDegree p T+18 := by linarith
    unfold totalDegree at hh
    exact_mod_cast hh
  obtain ⟨h,h'⟩ := D.crowded (by omega) hr he'
  refine ⟨h',?_⟩
  have hc : 10 ≤ D.full.card := by omega
  apply lt_of_le_of_lt _ (sum_lt_sum_of_nonempty
    (card_pos.mp (by omega : 0 < D.full.card))
      (fun _ hf => full_lower hx hp ht hm D hf))
  rw [sum_const,nsmul_eq_mul]
  linarith only [show (10:ℝ) ≤ D.full.card by exact_mod_cast hc]

end Liu.Link.Triangle
end
end

/-! ## SectorSeparation — Disjoint interiors of triangular cones by cancellation at common vertices -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace
namespace Liu.Link.Triangle
open Oler Oler.Local Graph HullGraph MeasureTheory Real Finset Metric
variable {X T F G : Finset Space} {p i j : Space}

structure Rep (p x : Space) (T F : Finset Space) (f : Space → ℝ) : Prop where
  onFace : ∀ i ∈ F, 0 < f i
  off : ∀ i ∉ F, f i = 0
  sum : ∑ i ∈ T, f i • ray p i = x

variable {x : Space} {f g : Space → ℝ}

theorem represent (hx : UnitSet X) (hp : p ∈ X)
    (ht : T ⊆ weighted X p) (hs : F ⊆ T) (h : x ∈ sector p F) :
    ∃ f, Rep p x T F f := by
  obtain ⟨u,hu,he,hp',_⟩ := h.1
  let f := fun i => if i ∈ F then u (ray p i) else 0
  refine ⟨f,fun i hi => by simp only [f,ite_eq_left hi]; exact hp' _ ⟨_,hi,rfl⟩,
    fun i hi => ite_eq_right hi,?_⟩
  have he' : hu.toFinset = insert (0:Space) (F.image (ray p)) := by
    ext y; simp
  have hn : (0:Space) ∉ F.image (ray p) := by
    intro hz
    obtain ⟨i,hi,he⟩ := mem_image.mp hz
    have := ray_unit (ht (hs hi))
    rw [he,norm_zero] at this
    norm_num at this
  rw [he,he',sum_insert hn,smul_zero,zero_add,
    sum_image ((Graph.injection hx hp).mono (show (F : Set Space) ⊆ weighted X p from
      fun _ h => ht (hs h)))]
  rw [← sum_subset hs (f := fun i => f i • ray p i)
    (fun _ _ hi => by simp [f,hi])]
  exact sum_congr rfl fun i hi => by simp [f,hi]

theorem Rep.nn (h : Rep p x T F f) (i : Space) : 0 ≤ f i := by
  by_cases hi : i ∈ F
  · exact (h.onFace i hi).le
  exact (h.off i hi).ge

theorem impossible (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T)
    (hF : F ∈ D.full) (hG : G ∈ D.full) (hne : F ≠ G)
    (hf : Rep p x T F f) (hg : Rep p x T G g) (hh : ∑ a ∈ T, g a ≤ ∑ a ∈ T, f a) : False := by
  obtain ⟨hF,hc,hb⟩ := mem_filter.mp hF
  have hs := (D.face_info hF).1
  have hw : ∃ a ∈ F, a ∉ G := by
    by_contra! h
    exact hne (D.maximal hF (mem_filter.mp hG).1 fun _ ha => h _ ha)
  obtain ⟨a,ha,ha'⟩ := hw
  let d := fun i => f i - g i
  obtain ⟨i,hi,hmax⟩ := exists_max_image F d ⟨a,ha⟩
  have hpos : 0 < d i := lt_of_lt_of_le (by simp [d,hg.off _ ha',hf.onFace _ ha]) (hmax a ha)
  let q := fun j => d j * (⟪ray p i,ray p j⟫ - 0.578)
  have hq : ∑ j ∈ T, q j ≤ 0 := by
    have he : (∑ j ∈ T, f j * ⟪ray p i,ray p j⟫) = ∑ j ∈ T, g j * ⟪ray p i,ray p j⟫ := by
      simpa only [inner_sum,real_inner_smul_right] using
        congrArg (fun z => ⟪ray p i,z⟫) (hf.sum.trans hg.sum.symm)
    simp only [q,d,mul_sub,sub_mul,sum_sub_distrib,← sum_mul]
    linarith only [he,hh]
  have hb' : 0.422*d i = q i := by
    rw [show q i = d i * (⟪ray p i,ray p i⟫ - 0.578) from rfl,
      real_inner_self_eq_norm_sq,ray_unit (ht (hs hi))];ring
  have hl : (∑ j ∈ T.erase i, if j ∈ F then -0.204*d i else 0) ≤ ∑ j ∈ T.erase i, q j := by
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hne',hj'⟩ := mem_erase.mp hj
    have hu := upper_pair hx hp ht hm (hs hi) hj' hne'
    split
    next hj =>
      have he := full_adjacent (N := linked p T) (fun k hk h => D.ne _ (hs hk) _ h rfl)
        hc hb hi hj hne'.symm
      have hh' := (adjacent_bound hx hp ht hm (hs hi) he).1
      exact le_trans (show -0.204*d i ≤ d i * (⟪ray p i,ray p j⟫-0.578) by
        linarith only [mul_le_mul_of_nonneg_left hh' hpos.le])
        (mul_le_mul_of_nonpos_right (hmax _ hj) (sub_nonpos.mpr hu))
    next hj =>
      have hd : d j ≤ 0 := by rw [show d j = f j - g j from rfl,hf.off _ hj]; linarith [hg.nn j]
      exact mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.mpr hu)
  have he : (T.erase i).filter (· ∈ F) = F.erase i := by
    ext j
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hs h.2⟩,h.2⟩⟩
  rw [← sum_filter,he,sum_const,card_erase_of_mem hi,hc,nsmul_eq_mul] at hl
  norm_num at hl
  linarith only [hl,hpos,hb',hq,sum_erase_add T q (hs hi)]

end Liu.Link.Triangle
end
end

/-! ## TriangleUnion — Reduction of (9.2) to a single volume bound outside the north polar region -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace
namespace Liu.Link.Triangle
open Oler Oler.Local Graph HullGraph MeasureTheory Real Finset Metric
variable {X T F G : Finset Space} {p i j : Space}

theorem disjoint (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T)
    (hF : F ∈ D.full) (hG : G ∈ D.full) (hne : F ≠ G) :
    Disjoint (sector p F) (sector p G) := by
  refine Set.disjoint_left.mpr ?_
  intro x ha hb
  obtain ⟨f,hf⟩ := represent hx hp ht (D.face_info (mem_filter.mp hF).1).1 ha
  obtain ⟨g,hg⟩ := represent hx hp ht (D.face_info (mem_filter.mp hG).1).1 hb
  rcases le_total (∑ a ∈ T, g a) (∑ a ∈ T, f a) with hh|hh
  · exact impossible hx hp ht hm D hF hG hne hf hg hh
  exact impossible hx hp ht hm D hG hF hne.symm hg hf hh

theorem sector_nullMeasurable (p : Space) (F : Finset Space) :
    NullMeasurableSet (sector p F) volume := by
  apply Convex.nullMeasurableSet
  apply Convex.inter _ (convex_ball ..)
  rw [convex_iff_forall_pos]
  rintro _ ⟨f,h,rfl,hf,hf'⟩ _ ⟨g,k,rfl,hg,hg'⟩ a b ha hb hab
  have hk : k.toFinset = h.toFinset := by rw [Subsingleton.elim k h]
  rw [hk] at hg' ⊢
  refine ⟨fun v => a*f v + b*g v,h,?_,fun v hv =>
    add_pos (mul_pos ha (hf v hv)) (mul_pos hb (hg v hv)),?_⟩
  · simp only [add_smul,mul_smul,sum_add_distrib,smul_sum]
  rw [sum_add_distrib,← mul_sum,← mul_sum,hf',hg',mul_one,mul_one,hab]

def union (D : Diagram p T) := ⋃ F ∈ D.full, sector p F

theorem union_eq (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T) :
    3*volume.real (union D) = ∑ F ∈ D.full, area p F := by
  have hd : (D.full : Set (Finset Space)).Pairwise
      (Function.onFun (AEDisjoint volume) (sector p)) :=
    fun _ hf _ hg hne => (disjoint hx hp ht hm D hf hg hne).aedisjoint
  have hn (F : Finset Space) (_ : F ∈ D.full) : volume (sector p F) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_right measure_ball_lt_top.ne
  rw [union,measureReal_biUnion_finset₀ hd (fun F _ => sector_nullMeasurable p F) hn,mul_sum]
  rfl

theorem union_lower (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T)
    (hk : 9 ≤ T.card) (he : 2*(3*(T.card:ℝ)-9) < totalDegree p T) :
    (∀ F ∈ D.faces, F.card ≤ 5) ∧ 4.4 < 3 * volume.real (union D) := by
  rw [union_eq hx hp ht hm]
  exact crowded_lower hx hp ht hm D hk he

/-- The missing-direction region needs an isoperimetric bound only when the edge count exceeds the target. -/
def NorthCover (X : Finset Space) (p : Space) : Prop :=
  let T := weighted X p
  (T.card = 9 ∨ T.card = 10) → (T.card:ℝ)-0.6 ≤ 12-kappa X p → Layers.Exposed X p →
    2*(3*(T.card:ℝ)-9) < totalDegree p T →
    ∀ D : Diagram p T, (∀ F ∈ D.faces, F.card ≤ 5) →
      ∃ B : Set Space, volume B ≠ ⊤ ∧ union D ⊆ B ∧ 3*volume.real B ≤ 4.22

theorem NorthCover.refined (h : NorthCover X p) (hx : UnitSet X) (hp : p ∈ X) :
    Layers.Refined X p := by
  intro hk hm he
  let T := weighted X p
  by_contra! hh
  obtain ⟨D⟩ := to_frame hx hp (show T ⊆ weighted X p from Finset.Subset.refl _)
  have hw : (T.card:ℝ)-0.6 ≤ Graph.weight p T := by
    change (T.card:ℝ)-0.6 ≤ Graph.weight p (weighted X p)
    rwa [total_weight]
  obtain ⟨hf,hu⟩ := union_lower hx hp (Finset.Subset.refl _) hw D (by omega) hh
  obtain ⟨B,hB,hsub,hb⟩ := h hk hm he hh D hf
  linarith only [hu,measureReal_mono hsub hB,hb]

end Liu.Link.Triangle
end
end
