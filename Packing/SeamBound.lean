module

public import Packing.SeamSplit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace Topology

/-! ## SeamCell — Independence of short-edge triangles and the indicator of affGt -/
namespace Liu.Link.Seam
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Oler.Local Graph Triangle HullGraph
variable {X T F G : Finset Space} {p i j k : Space}

theorem cross_bound {z : ℝ} (h : Band z) (s t : ℝ) :
    2*0.476*s*t - 0.102*(s^2+t^2) ≤ 2*s*t*z := by
  rcases le_total 0 (s*t) with h'|h'
  · linarith only [mul_le_mul_of_nonneg_left h.1 h',sq_nonneg (s-t)]
  · linarith only [mul_le_mul_of_nonpos_left h.2 h',sq_nonneg (s+t)]

theorem free_band (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : Band ⟪a,b⟫) (hac : Band ⟪a,c⟫) (hbc : Band ⟪b,c⟫) : Free a b c := by
  intro s t r h
  have h' : ⟪s • a + t • b + r • c,s • a + t • b + r • c⟫ = 0 := by rw [h,inner_zero_left]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm a b,real_inner_comm a c,
    real_inner_comm b c] at h'
  simp only [real_inner_self_eq_norm_sq,ha,hb,hc] at h'
  have hh : s^2 + t^2 + r^2 ≤ 0 := by
    linarith only [h',cross_bound hab s t,cross_bound hac s r,cross_bound hbc t r,
      sq_nonneg (s+t+r)]
  exact ⟨by nlinarith [sq_nonneg t,sq_nonneg r],by nlinarith [sq_nonneg s,sq_nonneg r],
    by nlinarith [sq_nonneg s,sq_nonneg t]⟩

theorem aff_three (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x ∈ Kepler.Geom.affGt {0} {a,b,c} ↔
      ∃ i j k : ℝ, 0 < i ∧ 0 < j ∧ 0 < k ∧ x = i • a + j • b + k • c := by
  have hf : (({0} : Set Space) ∪ {a,b,c}).Finite :=
    (Set.finite_singleton _).union (((Set.finite_singleton _).insert _).insert _)
  have he : hf.toFinset = {0,a,b,c} := by ext; simp;tauto
  have hn : (0:Space) ∉ ({a,b,c} : Finset Space) := by simp [ha.symm,hb.symm,hc.symm]
  have hn' : a ∉ ({b,c} : Finset Space) := by simp [hab,hac]
  constructor
  · rintro ⟨f,hfin,hx,hp,_⟩
    refine ⟨f a,f b,f c,hp _ (by simp),hp _ (by simp),hp _ (by simp),?_⟩
    rw [hx,he,sum_insert hn,sum_insert hn',sum_pair hbc,smul_zero,zero_add,add_assoc]
  rintro ⟨s,t,r,hs,ht,hr,rfl⟩
  refine ⟨fun z => if z = a then s else if z = b then t else if z = c then r
    else 1-s-t-r,hf,?_,?_,?_⟩
  · rw [he,sum_insert hn,sum_insert hn',sum_pair hbc]
    simp [hab.symm,hac.symm,hbc.symm,add_assoc]
  · intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl <;> simp [hab.symm,hac.symm,hbc.symm,hs,ht,hr]
  · rw [he,sum_insert hn,sum_insert hn',sum_pair hbc]
    simp [ha.symm,hb.symm,hc.symm,hab.symm,hac.symm,hbc.symm]
    ring

def cell (p : Space) (F : Finset Space) : Ink := fun x =>
  bit (x ∈ Kepler.Geom.affGt {0} (ray p '' (F:Set Space)))

theorem tri_cell (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T) (hF : F ∈ D.full) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ F = {i,j,k} ∧
      Free (ray p i) (ray p j) (ray p k) ∧
      cell p F = paint (ray p i) (ray p j) (ray p k) := by
  obtain ⟨hh,hc,hb⟩ := mem_filter.mp hF
  have hs := (D.face_info hh).1
  have had := fun {i j} (hi : i ∈ F) (hj : j ∈ F) (hne : i ≠ j) =>
    adjacent_bound hx hp ht hm (hs hi)
      (full_adjacent (N := linked p T) (fun i hi h => D.ne _ (hs hi) _ h rfl) hc hb hi hj hne)
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hc
  have hi : i ∈ ({i,j,k} : Finset Space) := by simp
  have hj : j ∈ ({i,j,k} : Finset Space) := by simp
  have hk : k ∈ ({i,j,k} : Finset Space) := by simp
  have hn (a) (ha : a ∈ T) : ray p a ≠ 0 := norm_ne_zero_iff.mp (by rw [ray_unit (ht ha)];norm_num)
  have hd := fun {i j} (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) =>
    show ray p i ≠ ray p j from fun he => hne (injection hx hp (ht hi) (ht hj) he)
  refine ⟨i,hs hi,j,hs hj,k,hs hk,hij,hik,hjk,rfl,free_band (ray_unit (ht (hs hi)))
    (ray_unit (ht (hs hj))) (ray_unit (ht (hs hk))) (had hi hj hij) (had hi hk hik)
      (had hj hk hjk),?_⟩
  funext x
  simp only [cell,paint,coe_insert,coe_singleton,Set.image_insert_eq,Set.image_singleton]
  exact congrArg bit (propext (aff_three (hn i (hs hi)) (hn j (hs hj)) (hn k (hs hk))
    (hd (hs hi) (hs hj) hij) (hd (hs hi) (hs hk) hik) (hd (hs hj) (hs hk) hjk)))

end Liu.Link.Seam

/-! ## SeamInk — Colors and jumps for the sum over complete faces -/
namespace Liu.Link.Seam
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Oler.Local Graph Triangle HullGraph
variable {X T F G : Finset Space} {p i j k : Space}

variable {I J : Finset (Finset Space)} {f g : Ink}

def ink (D : Diagram p T) : Ink := ∑ F ∈ D.full, cell p F
def weight (p x : Space) (e : Space × Space) := edge x (ray p e.1) (ray p e.2)

theorem reg_ink (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T) :
    Regular (ink D) := by
  refine reg_sum _ _ fun F hF => ?_
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,he⟩ := tri_cell hx hp ht hm D hF
  rw [he];exact regular_paint h

theorem ink_jump (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T)
    (h₀ : x ≠ 0) (hend : ∀ i ∈ T, ¬ End (ray p i) x) :
    jump x (ink D) = D.trace D.full (weight p x) := by
  rw [ink,map_sum,Frame.trace]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk,he,h,hc⟩ := tri_cell hx hp ht hm D hF
  rw [hc,paint_jump h h₀ (hend _ hi) (hend _ hj) (hend _ hk)]
  exact (D.tri_trace hF hij hik hjk (by rw [he];ext;simp)
    (fun i j => edge x (ray p i) (ray p j)) (fun _ _ => edge_symm ..)).symm

theorem ink_value (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T)
    (hb : x ∈ ball (0:Space) 1) : ink D x = bit (x ∈ Triangle.union D) := by
  have hc (F) : cell p F x = bit (x ∈ sector p F) := by
    simp [cell,sector,hb]
  unfold ink
  simp only [Finset.sum_apply]
  by_cases h : x ∈ Triangle.union D
  · obtain ⟨F,hF,hx'⟩ := Set.mem_iUnion₂.mp h
    rw [sum_eq_single_of_mem F hF,hc]
    · simp [bit,hx',h]
    intro G hG hne
    have hn : x ∉ sector p G :=
      fun hh => Set.disjoint_left.mp (Triangle.disjoint hx hp ht hm D hG hF hne) hh hx'
    simp [hc,bit,hn]
  rw [sum_eq_zero]
  · simp [bit,h]
  intro F hF
  have hn : x ∉ sector p F := fun hh => h (Set.mem_iUnion₂.mpr ⟨F,hF,hh⟩)
  simp [hc,bit,hn]

theorem link_reverse (p : Space) (T : Finset Space) (i) (hi : i ∈ T)
    (j) (_hj : j ∈ T) (h : j ∈ linked p T i) : i ∈ linked p T j := by
  obtain ⟨hm,hh⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hm).1.symm,hi⟩,?_⟩
  unfold Graph.adjacent
  rw [real_inner_comm]
  exact hh

end Liu.Link.Seam

/-! ## SeamFan — Filling an even boundary with an auxiliary direction avoiding finitely many planes -/
namespace Liu.Link.Seam
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Oler.Local Graph Triangle HullGraph
variable {X T F G : Finset Space} {p i j k : Space}

variable {I J : Finset (Finset Space)} {f g : Ink}

def Generic (p : Space) (T : Finset Space) (w : Space) :=
  w ≠ 0 ∧ ∀ i ∈ T, ∀ j ∈ T, wall (ray p i) (ray p j) w ≠ 0

theorem generic_exists (p : Space) (T : Finset Space) : ∃ w, Generic p T w := by
  have h : ∀ᵐ w : Space ∂volume, w ≠ 0 := by rw [ae_iff];simp
  have hu : ∀ᵐ w : Space ∂volume, ∀ i ∈ T, ∀ j ∈ T, wall (ray p i) (ray p j) w ≠ 0 :=
    (eventually_all_finset T).mpr fun _ _ =>
      (eventually_all_finset T).mpr fun _ _ => off (wall_data ..).1
  exact (h.and hu).exists

theorem free_wall (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : Band ⟪a,b⟫)
    (hw : wall a b w ≠ 0) : Free a b w := by
  intro s t r he
  have hh := congrArg (wall a b) he
  obtain ⟨_,h₁,h₂⟩ := wall_data a b
  simp only [map_add,map_smul,h₁,h₂,smul_eq_mul,mul_zero,zero_add,map_zero] at hh
  have hr := (mul_eq_zero.mp hh).resolve_right hw
  rw [hr,zero_smul,add_zero] at he
  have ha' := congrArg (fun x => ⟪x,a⟫) he
  have hb' := congrArg (fun x => ⟪x,b⟫) he
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,ha,hb,
    real_inner_comm a b,inner_zero_left] at ha' hb'
  have hs : (s-t)*(1-⟪a,b⟫) = 0 := by linarith
  have ht : (s+t)*(1+⟪a,b⟫) = 0 := by linarith
  have h₃ := (mul_eq_zero.mp hs).resolve_right (by linarith [h.2])
  have h₄ := (mul_eq_zero.mp ht).resolve_right (by linarith [h.1])
  exact ⟨by linarith,by linarith,hr⟩

def fan (D : Diagram p T) (I : Finset (Finset Space)) (w : Space) :=
  D.trace I (fun e => paint (ray p e.1) (ray p e.2) w)

theorem ends_in (D : Diagram p T) (hf : F ∈ D.faces) {e : Space × Space}
    (he : e ∈ D.links F) : e.1 ∈ T ∧ e.2 ∈ T ∧ e.2 ∈ linked p T e.1 := by
  obtain ⟨i,j⟩ := e
  obtain ⟨hi,hj,h,_⟩ := D.mem_links.mp he
  exact ⟨(D.face_info hf).1 hi,(D.face_info hf).1 hj,h⟩

theorem fan_data (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T) (hI : I ⊆ D.holes)
    (hev : D.evenEnds I) (hw : Generic p T w) :
    Regular (fan D I w) ∧
    ∀ x ≠ 0, (∀ i ∈ T, ¬ End (ray p i) x) → ¬ End w x →
       jump x (fan D I w) = D.trace I (weight p x) := by
  have hF (F) (hf : F ∈ I) (e) (he : e ∈ D.links F) :
      Free (ray p e.1) (ray p e.2) w := by
    obtain ⟨hi,hj,h⟩ := ends_in D (D.holes_sub (hI hf)) he
    exact free_wall (ray_unit (ht hi)) (ray_unit (ht hj))
      (adjacent_bound hx hp ht hm hi h) (hw.2 _ hi _ hj)
  constructor
  · exact reg_sum _ _ fun F h => reg_sum _ _ fun e he => regular_paint (hF F h e he)
  intro x h₀ hend hw'
  let z := fun i => edge x (ray p i) w
  have ha (F) (hf : F ∈ I) (e) (he : e ∈ D.links F) :
      jump x (paint (ray p e.1) (ray p e.2) w) = weight p x e + (z e.1 + z e.2) := by
    obtain ⟨hi,hj,_⟩ := ends_in D (D.holes_sub (hI hf)) he
    rw [paint_jump (hF F hf e he) h₀ (hend _ hi) (hend _ hj) hw',
      edge_symm x w,add_assoc,add_comm (edge x (ray p e.2) w)]
    rfl
  unfold fan Frame.trace
  rw [map_sum]
  have h := hev pair_zero z
  conv_rhs => rw [← add_zero (∑ F ∈ I, ∑ e ∈ D.links F, weight p x e),← h,← sum_add_distrib]
  refine sum_congr rfl fun F hf => ?_
  rw [map_sum,← sum_add_distrib]
  exact sum_congr rfl (ha F hf)

end Liu.Link.Seam

/-! ## SeamDecompose — Parity coverage by triangular cones as a sum modulo two of two pieces with small boundaries -/
namespace Liu.Link.Seam
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Oler.Local Graph Triangle HullGraph
variable {X T F G : Finset Space} {p i j k : Space}

variable {I J : Finset (Finset Space)} {f g : Ink}

structure Charged (D : Diagram p T) (w : Space) (I : Finset (Finset Space)) (f : Ink) : Prop where
  sub : I ⊆ D.holes
  reg : Regular f
  formula : ∀ x ≠ 0, (∀ i ∈ T, ¬ End (ray p i) x) → ¬ End w x →
    jump x f = D.trace I (weight p x)

theorem decompose (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T)
    (hk : 9 ≤ T.card) (he : 2*(3*(T.card:ℝ)-9) < totalDegree p T) :
    ∃ w ≠ 0, ∃ I J f g, ink D = f+g ∧ Charged D w I f ∧ Charged D w J g ∧
      (D.width I = 0 ∧ D.width J ≤ 5 ∨ D.width I = 4 ∧ D.width J = 4) := by
  have he' : 6*T.card < (∑ i ∈ T, (linked p T i).card)+18 := by
    have hh : 6*(T.card:ℝ) < totalDegree p T+18 := by linarith
    unfold totalDegree at hh
    exact_mod_cast hh
  obtain ⟨w,hw⟩ := generic_exists p T
  obtain ⟨I,hI,hev,hs⟩ := D.split_holes (link_reverse p T) (by omega) he'
  obtain ⟨hr,hg⟩ := fan_data hx hp ht hm D hI hev hw
  let J := D.holes \ I
  let f := fan D I w
  refine ⟨w,hw.1,I,J,f,ink D + f,?_,⟨hI,hr,hg⟩,
    ⟨sdiff_subset,reg_add (reg_ink hx hp ht hm D) hr,?_⟩,?_⟩
  · rw [add_left_comm,show f+f=0 from funext fun x => two (f x),add_zero]
  · intro x h₀ hend hw'
    have h : D.trace J (weight p x) + D.trace I (weight p x) = D.trace D.holes (weight p x) :=
      sum_sdiff (f := fun F => ∑ e ∈ D.links F, weight p x e) hI
    unfold f
    rw [map_add,ink_jump hx hp ht hm D h₀ hend,hg x h₀ hend hw',
      D.trace_eq (D.tight_rank (by omega) he') (by omega) pair_zero,
      ← h,add_assoc,pair_zero,add_zero]
  · convert hs using 4 <;> ext <;> simp [J]

end Liu.Link.Seam

/-! ## SeamRim — Covering the jumps by edges with a cost and vertices at zero cost -/
namespace Liu.Link.Seam
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Oler.Local Graph Triangle HullGraph
variable {X T F G : Finset Space} {p i j k : Space}

variable {I J : Finset (Finset Space)} {f g : Ink}

open Flux
theorem diagonal (h : End a x) : direction x ∈ Graph.arc a a := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨a,left_mem_segment ..,by rw [direction_smul _ ht]⟩

theorem rim (ht : T ⊆ weighted X p) (D : Diagram p T)
    (hw : w ≠ 0) (h : Charged D w I f) (v : Bit) :
    ∃ E, Rim (patch f v) E ∧ ArcTube.Short E ∧ cost E ≤ D.width I * (2*theta) := by
  let V := insert (direction w) (T.image (ray p))
  let P := V.image (fun a => (a,a))
  let R := (I.biUnion D.links).image fun e => (ray p e.1,ray p e.2)
  have hv (a) (ha : a ∈ V) : ‖a‖ = 1 := by
    rcases mem_insert.mp ha with rfl|h'
    · exact unit_norm (unit_mem hw)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact ray_unit (ht hi)
  have hr : ArcTube.Short R := by
    intro e he
    obtain ⟨e,hmem,rfl⟩ := mem_image.mp he
    obtain ⟨F,hF,hE⟩ := mem_biUnion.mp hmem
    obtain ⟨hi,hj,hl⟩ := ends_in D (D.holes_sub (h.sub hF)) hE
    exact ⟨ray_unit (ht hi),ray_unit (ht hj),(mem_filter.mp hl).2⟩
  refine ⟨R ∪ P,?_,?_,?_⟩
  · intro x hx hb h₀
    by_cases ht' : ∀ i ∈ T, ¬ End (ray p i) x
    · by_cases hw' : End w x
      · have hd : direction x = direction w := by
          obtain ⟨t,ht,rfl⟩ := hw';rw [direction_smul _ ht]
        exact ⟨(direction w,direction w),mem_union_right _ (mem_image_of_mem _ (mem_insert_self ..)),
          direction w,left_mem_segment ..,by
            change ‖direction w‖⁻¹ • direction w = direction x
            rw [hd,unit_norm (unit_mem hw),inv_one,one_smul]⟩
      by_contra he
      apply frontier_jump hx hb
      rw [h.formula x h₀ ht' hw',Frame.trace]
      refine sum_eq_zero fun F hF => sum_eq_zero fun e he' => ?_
      by_contra hn
      exact he ⟨(ray p e.1,ray p e.2),mem_union_left _ (mem_image_of_mem _
        (mem_biUnion.mpr ⟨F,hF,he'⟩)),edge_arc hn h₀⟩
    push Not at ht'
    obtain ⟨i,hi,ha⟩ := ht'
    exact ⟨(ray p i,ray p i),mem_union_right _ (mem_image_of_mem _
      (mem_insert_of_mem (mem_image_of_mem _ hi))),diagonal ha⟩
  · intro e he
    rcases mem_union.mp he with h'|h'
    · exact hr e h'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    exact ⟨hv _ ha,hv _ ha,by
      change cos (2*theta) ≤ ⟪a,a⟫
      rw [real_inner_self_eq_norm_sq,hv a ha,one_pow]
      exact cos_le_one _⟩
  · have he : cost (R ∪ P) = cost R := by
      symm
      refine sum_subset subset_union_left ?_
      intro e hem her
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ((mem_union.mp hem).resolve_left her)
      change arccos ⟪a,a⟫ = 0
      rw [real_inner_self_eq_norm_sq,hv _ ha,one_pow,arccos_one]
    rw [he]
    have hc : R.card ≤ D.width I := card_image_le.trans card_biUnion_le
    have hp : 0 ≤ theta := by unfold theta;positivity
    have hsum : cost R ≤ ∑ _ ∈ R, 2*theta := sum_le_sum fun e h' =>
      (arccos_le_arccos (hr e h').2.2).trans_eq
        (arccos_cos (by positivity) (by unfold theta;linarith [pi_pos]))
    rw [sum_const,nsmul_eq_mul] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Liu.Link.Seam

/-! ## SeamArea — Volume bound for the smaller color class -/
namespace Liu.Link.Seam
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Oler.Local Graph Triangle HullGraph
variable {X T F G : Finset Space} {p i j k : Space}

variable {I J : Finset (Finset Space)} {f g : Ink}

open Layers
variable {s t : ℝ}

def Minor (f : Ink) (s : ℝ) : Prop :=
  ∃ v : Bit, ∃ B : Set Space, volume B ≠ ⊤ ∧ 3*volume.real B ≤ s ∧
    ∀ᵐ x ∂volume, x ∈ ball (0:Space) 1 → f x ≠ v → x ∈ B

theorem minor_add (hf : Minor f s) (hg : Minor g t) : Minor (f+g) (s+t) := by
  obtain ⟨v,B,hB,hs,h⟩ := hf
  obtain ⟨v',C,hC,ht,h'⟩ := hg
  refine ⟨v+v',B ∪ C,measure_union_ne_top hB hC,?_,?_⟩
  · linarith only [hs,ht,measureReal_union_le (μ := volume) B C]
  filter_upwards [h,h'] with x hx hx' hb hn
  by_cases he : f x = v
  · exact .inr (hx' hb (fun h => hn (congrArg₂ (·+·) he h)))
  exact .inl (hx hb he)

theorem small_side (h : Regular f)
    (hs : 3*volume.real (patch f 1) ≤ s ∨ 4*π-3*volume.real (patch f 1) ≤ s) :
    Minor f s := by
  have hu : patch f 1 ⊆ ball (0:Space) 1 := Set.inter_subset_left
  rcases hs with hs|hs
  · refine ⟨0,patch f 1,measure_ne_top_of_subset hu measure_ball_lt_top.ne,hs,?_⟩
    filter_upwards [h] with x hx hb hn
    exact ⟨hb,((cases_bit (f x)).resolve_left hn) ▸ hx⟩
  refine ⟨1,ball (0:Space) 1 \ patch f 1,
    measure_ne_top_of_subset Set.sdiff_subset measure_ball_lt_top.ne,?_,?_⟩
  · rw [measureReal_sdiff hu (patch_open ..).measurableSet measure_ball_lt_top.ne]
    have hb := Oler.Edge.full_ball
    rw [volume.addHaar_real_closedBall 0 zero_le_one,one_pow,one_mul] at hb
    linarith
  filter_upwards [h] with x hx hb hn
  exact ⟨hb,fun hh => hn (side_unique hx hh.2)⟩

theorem minor (H : Isoperimetry) (ht : T ⊆ weighted X p) (D : Diagram p T)
    (hw : w ≠ 0) (h : Charged D w I f) (hs : 0 ≤ s)
    (hb : ((D.width I:ℝ)*(2*theta))^2 ≤ s*(4*π-s)) : Minor f s := by
  obtain ⟨E,he,he',hl⟩ := rim ht D hw h 1
  apply small_side h.reg
  by_contra! hh
  let A := 3*volume.real (patch f 1)
  have ha : s < A := hh.1
  have ha' : s < 4*π-A := hh.2
  have h' := ArcTube.compare H (patch_open f 1) Set.inter_subset_left he he'
    (show A = 3*volume.real (patch f 1) from rfl) (hs.trans_lt ha)
      (by linarith only [ha',hs])
  have h₁ : A*(4*π-A) ≤ (cost E)^2 := (sqrt_le_iff.mp h').2
  have h₂ := pow_le_pow_left₀ (show 0 ≤ cost E from sum_nonneg fun _ _ => arccos_nonneg _) hl 2
  linarith only [hb,h₁,h₂,mul_pos (sub_pos.mpr ha) (sub_pos.mpr ha')]

theorem minor_width (H : Isoperimetry) (ht : T ⊆ weighted X p) (D : Diagram p T)
    (hw : w ≠ 0) (h : Charged D w I f) :
    (D.width I = 0 → Minor f 0) ∧ (D.width I = 4 → Minor f 2.19) ∧
      (D.width I ≤ 5 → Minor f 4.22) := by
  have hh : π^2 ≤ 3.141593^2 := pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2
  refine ⟨fun hz => minor H ht D hw h le_rfl (by simp [hz]),?_,?_⟩
  · intro he
    apply minor H ht D hw h (by norm_num)
    rw [he];norm_num [theta];linarith only [hh,pi_gt_d6]
  intro he
  apply minor H ht D hw h (by norm_num)
  have hp : 0 ≤ theta := by unfold theta;positivity
  have hu : (D.width I:ℝ) ≤ 5 := by exact_mod_cast he
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hu
    (show 0 ≤ 2*theta by positivity)) 2).trans
  unfold theta
  linarith only [hh,pi_gt_d6]

end Liu.Link.Seam

/-! ## SeamBound — Excluding more than 3k−9 edges using two regions of small area -/
namespace Liu.Link.Seam
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Oler.Local Graph Triangle HullGraph
variable {X T F G : Finset Space} {p i j k : Space}

variable {I J : Finset (Finset Space)} {f g : Ink}

open Flux Layers
theorem minor_ink (H : Isoperimetry) (hx : UnitSet X) (hp : p ∈ X)
    (ht : T ⊆ weighted X p) (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T) (D : Diagram p T)
    (hk : 9 ≤ T.card) (he : 2*(3*(T.card:ℝ)-9) < totalDegree p T) :
    Minor (ink D) 4.38 := by
  obtain ⟨w,hw,I,J,f,g,heq,hf,hg,hs⟩ := decompose hx hp ht hm D hk he
  have h₁ := minor_width H ht D hw hf
  have h₂ := minor_width H ht D hw hg
  rw [heq]
  rcases hs with h|h
  · obtain ⟨v,B,hB,hb,ha⟩ := minor_add (h₁.1 h.1) (h₂.2.2 h.2)
    exact ⟨v,B,hB,by linarith,ha⟩
  convert minor_add (h₁.2.1 h.1) (h₂.2.1 h.2) using 1
  norm_num

theorem degree_bound (H : Isoperimetry) (hx : UnitSet X) (hp : p ∈ X)
    (ht : T ⊆ weighted X p) (hm : (T.card:ℝ)-0.6 ≤ Graph.weight p T)
    (hk : 9 ≤ T.card) (hu : Exposed X p) :
    totalDegree p T ≤ 2*(3*(T.card:ℝ)-9) := by
  by_contra! he
  obtain ⟨D⟩ := to_frame hx hp ht
  obtain ⟨v,B,hB,hb,ha⟩ := minor_ink H hx hp ht hm D hk he
  obtain ⟨u,hu,hu'⟩ := hu
  have bound (S : Set Space) (hs : S ⊆ ball (0:Space) 1)
      (hv : ∀ x ∈ S, bit (x ∈ Triangle.union D) ≠ v) : 3*volume.real S ≤ 4.38 := by
    have he' : S ≤ᵐ[volume] B := by
      filter_upwards [ha] with x hx' h
      apply hx' (hs h)
      rw [ink_value hx hp ht hm D (hs h)]
      exact hv x h
    have hh : volume.real S ≤ volume.real B := ENNReal.toReal_mono hB (measure_mono_ae he')
    linarith only [hh,hb]
  have hc := north_complement hx hp ht D u
  rcases cases_bit v with rfl|rfl
  · have ht' := bound _ (hc.trans Set.sdiff_subset) (fun x h => by simp [bit,h])
    linarith only [ht',(union_lower hx hp ht hm D hk he).2]
  have ht' := bound _ ((north_in p T u).trans Set.sdiff_subset)
    (fun x h => by simp [bit,show x ∉ Triangle.union D from fun h' => (hc h').2 h])
  linarith only [ht',north_lower ht (unit_norm hu) hu',pi_gt_three]

theorem refined (H : Isoperimetry) (hx : UnitSet X) (hp : p ∈ X) :
    Refined X p := by
  intro hk hm he
  apply degree_bound H hx hp (Finset.Subset.refl _) _ (by omega) he
  rw [total_weight];exact hm

theorem north_criterion (H : Isoperimetry) : NorthCriterion := by
  intro X hx _ i _ _ _ _ hk hm he hg
  exact False.elim ((not_lt_of_ge (refined H hx (site_mem i) hk hm he)) hg)

end Liu.Link.Seam

namespace Liu.Link
open Oler MeasureTheory

theorem Results.seams (H : Results) (v : Layers.ParallelLaw) (f : CriticalFlux)
    {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty) {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/Real.sqrt 2 < volume.real (parallel X r) :=
  H.boundary v f (Seam.north_criterion v.connected) hx hne hr

end Liu.Link
