module

public import Packing.Bisection

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise Topology RealInnerProductSpace

/-! ## Prism — Parallel bodies of triples and triangular prisms -/
namespace Liu.Link.Triangle
open Tube
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

def normal (v w : Space) : Space :=
  !₂[v 1*w 2-v 2*w 1, v 2*w 0-v 0*w 2, v 0*w 1-v 1*w 0]

theorem dot (v w : Space) : ⟪v,w⟫ = v 0*w 0 + v 1*w 1 + v 2*w 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,mul_comm]

theorem perpendicular (v w : Space) : ⟪normal v w,v⟫ = 0 ∧ ⟪normal v w,w⟫ = 0 := by
  simp [dot,normal]
  constructor <;> ring

theorem gram (v w : Space) : ‖normal v w‖^2 = ‖v‖^2*‖w‖^2 - ⟪v,w⟫^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,dot,normal]
  ring

theorem heron (p q z : Space) :
    let a := dist p q
    let b := dist p z
    let c := dist q z
    4*‖normal (q-p) (z-p)‖^2 = (a+b+c)*(a+b-c)*(a+c-b)*(b+c-a) := by
  dsimp
  rw [gram,dist_comm p q,dist_comm p z,dist_eq_norm,dist_eq_norm,dist_eq_norm,
    ← sub_sub_sub_cancel_right q z p]
  generalize hv : q-p = v
  generalize hw : z-p = w
  have h := norm_sub_sq_real v w
  calc
    _ = 4*‖v‖^2*‖w‖^2-(‖v‖^2+‖w‖^2-‖v-w‖^2)^2 := by rw [h]; ring
    _ = _ := by ring

private theorem triple {a b c d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ha' : a ≤ d) (hb' : b ≤ d) (hc' : c ≤ d) (hd : d < 2) :
    3*(2-d) ≤ (a+b+c)*(a+b-c)*(a+c-b)*(b+c-a) := by
  have h₀ : 0 < 2-d := by linarith
  have hp : 0 ≤ (a+b-c)*(a+c-b) := mul_nonneg (by linarith) (by linarith)
  have h₁ : 2-d ≤ (a+b-c)*(a+c-b)*(b+c-a) := by
    rcases le_total a b with h|h
    · rcases le_total b c with k|k
      · calc
          _ = (2-d)*1*1 := by ring
          _ ≤ _ := by gcongr <;> linarith
      calc
        _ = 1*(2-d)*1 := by ring
        _ ≤ _ := by gcongr <;> linarith
    rcases le_total a c with k|k
    · calc
        _ = (2-d)*1*1 := by ring
        _ ≤ _ := by gcongr <;> linarith
    calc
      _ = 1*1*(2-d) := by ring
      _ ≤ _ := by gcongr <;> linarith
  simp only [mul_assoc] at h₁ ⊢
  exact mul_le_mul (by linarith) h₁ h₀.le (by linarith)

variable {p q z : Space} {r d : ℝ}

theorem altitude (ha : 1 ≤ dist p q) (hb : 1 ≤ dist p z) (hc : 1 ≤ dist q z)
    (ha' : dist p q ≤ d) (hb' : dist p z ≤ d) (hc' : dist q z ≤ d) (hd : d < 2) :
    0.85*(2-d) ≤ ‖normal (q-p) (z-p)‖ := by
  have h := triple ha hb hc ha' hb' hc' hd
  rw [← show 4*‖normal (q-p) (z-p)‖^2 = _ from heron p q z] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [mul_nonneg (show 0 ≤ d-1 by linarith) (show 0 ≤ 2-d by linarith)]

def matrix (v w : Space) (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i => ![v i,w i,b*normal v w i]

theorem det (v w : Space) (b : ℝ) : (matrix v w b).det = b*‖normal v w‖^2 := by
  simp [matrix,Matrix.det_fin_three,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,normal]
  ring

theorem cols (v w : Space) (b : ℝ) (x : Space) :
    Matrix.toLpLin 2 2 (matrix v w b) x =
      x 0 • v + x 1 • w + (x 2*b) • normal v w := by
  apply PiLp.ext
  intro i
  simp [Matrix.ofLp_toLpLin,Matrix.mulVec,dotProduct,Fin.sum_univ_three,matrix]
  ring

def box : BM.Box where
  lo := ![0,0,-1]
  hi := ![1,1,1]
  ordered i := by fin_cases i <;> norm_num

theorem box_vol : volume.real box.rect = 2 := by
  rw [BM.Box.volume_rect,Fin.prod_univ_three]
  norm_num [box,BM.Box.side]

def flip (c : Space) (S : Set Space) : Set Space := (fun x => -x+c) ⁻¹' S
theorem flipped (c : Space) (S : Set Space) : volume (flip c S) = volume S := by
  change volume (Neg.neg ⁻¹' ((fun x => x+c) ⁻¹' S)) = volume S
  rw [Measure.measure_preimage_neg,measure_preimage_add_right]

theorem in_triangle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    p + (a • (q-p) + b • (z-p)) ∈ hull {p,q,z} := by
  have hp : p ∈ hull {p,q,z} := subset_convexHull ℝ _ (by simp)
  have hq : q ∈ hull {p,q,z} := subset_convexHull ℝ _ (by simp)
  have hz : z ∈ hull {p,q,z} := subset_convexHull ℝ _ (by simp)
  let K := hull {p,q,z}
  have cv : Convex ℝ K := convex_convexHull _ _
  by_cases h : a+b = 0
  · simpa [show a=0 by linarith,show b=0 by linarith] using hp
  have h₀ := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  have h₁ := cv hq hz (div_nonneg ha h₀.le) (div_nonneg hb h₀.le)
    (show a/(a+b)+b/(a+b)=1 by rw [← add_div,div_self h])
  have h₂ := cv hp h₁ (sub_nonneg.mpr hs) h₀.le (sub_add_cancel 1 (a+b))
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h,mul_div_cancel₀ _ h] at h₂
  convert h₂ using 1
  module

def block (p q z : Space) (r : ℝ) := piece {p,q,z} r {p,q,z}

theorem vertical {u : ℝ} (h : |u| * ‖normal (q-p) (z-p)‖ ≤ r) :
    u • normal (q-p) (z-p) ∈ fibre {p,q,z} {p,q,z} r := by
  let n := normal (q-p) (z-p)
  obtain ⟨h₁,h₂⟩ := perpendicular (q-p) (z-p)
  rw [inner_sub_right,sub_eq_zero] at h₁ h₂
  refine ⟨by rwa [norm_smul,Real.norm_eq_abs],u*⟪n,p⟫,?_⟩
  intro x hx
  rw [real_inner_smul_left]
  have he : ⟪n,x⟫ = ⟪n,p⟫ := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [n,h₁,h₂]
  rw [he]
  simp [hx]

theorem prism (hr : 0 < r) (hn : 0 < ‖normal (q-p) (z-p)‖) :
    r*‖normal (q-p) (z-p)‖ ≤ volume.real (block p q z r) := by
  let v := q-p
  let w := z-p
  let n := normal v w
  let b := r/‖n‖
  let L := Matrix.toLpLin 2 2 (matrix v w b)
  let U := block p q z r
  have h₁ : volume U ≠ ⊤ := measure_ne_top_of_subset
    (piece_sub (by simp [labels] : ({p,q,z}:Finset Space) ∈ labels {p,q,z}))
    (parallel_compact _ _).measure_lt_top.ne
  have h₂ : volume (flip (q+z) U) = volume U := flipped _ _
  have hb : 0 < b := div_pos hr hn
  have sub : (fun x => x+p) '' (L '' box.rect) ⊆ U ∪ flip (q+z) U := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨a,a'⟩ : 0 ≤ x 0 ∧ x 0 ≤ 1 := box.mem.mp hx 0
    obtain ⟨c,c'⟩ : 0 ≤ x 1 ∧ x 1 ≤ 1 := box.mem.mp hx 1
    have h₃ : |x 2 * b| * ‖n‖ ≤ r := by
      have hi : |x 2| ≤ 1 := abs_le.mpr (box.mem.mp hx 2)
      rw [abs_mul,abs_of_pos hb,mul_assoc,show b*‖n‖ = r from div_mul_cancel₀ r hn.ne']
      exact mul_le_of_le_one_left hr.le hi
    change L x + p ∈ U ∪ flip _ U
    rw [show L x = _ from cols v w b x]
    by_cases h : x 0+x 1 ≤ 1
    · left
      exact Set.mem_add.mpr ⟨_,in_triangle a c h,_,vertical h₃,by unfold v w; abel⟩
    right
    change -(_+p)+(q+z) ∈ U
    refine Set.mem_add.mpr ⟨_,in_triangle (p := p) (q := q) (z := z) (sub_nonneg.mpr a')
      (sub_nonneg.mpr c') (by linarith),_,vertical (u := -(x 2*b)) (by rwa [abs_neg]),?_⟩
    unfold v w
    module
  have he := (measureReal_mono (μ := volume) sub
    (measure_union_ne_top h₁ (h₂.symm ▸ h₁))).trans (measureReal_union_le _ _)
  have hi (S : Set Space) : volume ((fun x => x+p) '' S) = volume S := by
    have he' : (fun x => x+p) '' S = p +ᵥ S := by
      exact Set.image_congr fun x _ => add_comm x p
    rw [he',measure_vadd]
  rw [measureReal_def,hi,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),← measureReal_def,box_vol,measureReal_def,
    measureReal_def,h₂] at he
  have hl : L.det = r*‖n‖ := by
    rw [LinearMap.det_toLpLin,det]
    change r/‖n‖*‖n‖^2 = _
    have hh : 0 < ‖n‖ := hn
    field_simp
  rw [hl,abs_of_pos (mul_pos hr hn)] at he
  change r*‖n‖ ≤ (volume U).toReal
  linarith only [he]

end Liu.Link.Triangle

/-! ## HalfCylinder — Exterior half-cylinders along triangle edges -/
namespace Liu.Link.Triangle
open Tube
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

variable {p q z : Space} {r : ℝ} {X : Finset Space}

def faces (X : Finset Space) := (labels X).filter fun A => A.card ≠ 1

theorem decomposition (hne : X.Nonempty) (hr : 0 < r) :
    volume.real (parallel X r) = 4*π*r^3/3 + ∑ A ∈ faces X, volume.real (piece X r A) := by
  have hs : (labels X).filter (fun A => A.card = 1) = (labels X).filter (fun A => degree A = 3) := by
    rw [singles]
    ext A
    constructor
    · intro h
      obtain ⟨ha,hc⟩ := mem_filter.mp h
      obtain ⟨p,rfl⟩ := card_eq_one.mp hc
      exact mem_image.mpr ⟨p,(info ha).1 (mem_singleton_self _),rfl⟩
    rintro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    simp [labels,hp]
  rw [volume_sum hne,← sum_filter_add_sum_filter_not _ (fun A => A.card = 1)]
  apply congrArg (· + ∑ A ∈ faces X, volume.real (piece X r A))
  rw [hs]
  have hc := cubic hne
  rw [coeff,← sum_filter] at hc
  calc
    _ = ∑ A ∈ (labels X).filter (fun A => degree A = 3), r^3*volume.real (piece X 1 A) := by
      refine sum_congr rfl fun A h => ?_
      rw [scale_volume (mem_filter.mp h).1 hr,(mem_filter.mp h).2]
    _ = _ := by rw [← mul_sum,hc]; ring

theorem cylinder (hne : p ≠ q) (hr : 0 < r) :
    π*r^2*dist p q ≤ volume.real (piece {p,q} r {p,q}) := by
  have he : faces {p,q} = {{p,q}} := by
    ext A
    constructor
    · intro h
      obtain ⟨hh,hc⟩ := mem_filter.mp h
      obtain ⟨hs,hn⟩ := info hh
      have hv := card_pos.mpr hn
      exact mem_singleton.mpr (eq_of_subset_of_card_le hs (by simp [hne]; omega))
    intro h; rw [mem_singleton.mp h]; simp [faces,labels,hne]
  have h := segment_bound (X := {p,q}) (p := p) (q := q)
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hr
  rw [decomposition (by simp) hr,he,sum_singleton] at h
  linarith

def inward (p q z : Space) := ‖q-p‖^2 • (z-p) - ⟪q-p,z-p⟫ • (q-p)
def ties (p q z : Space) := {x : Space | ⟪inward p q z,x-p⟫ = 0}

theorem ties_null (hn : 0 < ‖normal (q-p) (z-p)‖) : volume (ties p q z) = 0 := by
  let w := inward p q z
  have h₀ : w ≠ 0 := by
    have h : ⟪w,z-p⟫ = ‖normal (q-p) (z-p)‖^2 := by
      unfold w inward
      rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,gram]
      ring
    intro he
    rw [he,inner_zero_left] at h
    exact (pow_pos hn 2).ne h
  have hv : (ℝ ∙ w)ᗮ ≠ ⊤ := fun h => h₀ (by
    have h₁ : w ∈ ℝ ∙ w := Submodule.mem_span_singleton_self _
    simpa [(Submodule.orthogonal_eq_top_iff _).mp h] using h₁)
  have he : ties p q z = (fun x => x + -p) ⁻¹' (↑((ℝ ∙ w)ᗮ) : Set Space) := by
    ext x
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ) (u := w)
      (v := x-p)).symm
  rw [he,measure_preimage_add_right,volume.addHaar_submodule _ hv]

theorem tied {v u : Space} (hv : v ∈ hull {p,q}) (hu : ⟪u,q⟫ = ⟪u,p⟫)
    (hz : ⟪u,z⟫ = ⟪u,p⟫) : v+u ∈ ties p q z := by
  rw [hull,coe_insert,coe_singleton,convexHull_pair,segment_eq_image'] at hv
  obtain ⟨a,_,rfl⟩ := hv
  change ⟪inward p q z, _⟫ = 0
  have hh : ⟪inward p q z, q-p⟫ = 0 := by
    rw [inward,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,real_inner_comm (z-p) (q-p)]
    ring
  rw [show p+a • (q-p) + u - p = a • (q-p)+u by abel,inner_add_right,real_inner_smul_right,
    hh,real_inner_comm u (inward p q z),inward,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,inner_sub_right u,inner_sub_right u,hu,hz]
  ring

def side (p q z : Space) (r : ℝ) := piece {p,q,z} r {p,q}

theorem outward {v u : Space} (hv : v ∈ hull {p,q}) (hr : ‖u‖ ≤ r)
    (hu : ⟪u,q⟫ = ⟪u,p⟫) (hz : ⟪u,z⟫ < ⟪u,p⟫) : v+u ∈ side p q z r := by
  have h₁ : z ≠ p := fun e => hz.ne (by rw [e])
  have h₂ : z ≠ q := fun e => hz.ne (by rw [e,hu])
  refine Set.mem_add.mpr ⟨v,hv,u,⟨hr,⟪u,p⟫,?_⟩,rfl⟩
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> simp [hu,h₁,h₂,hz.le,hz.ne]

theorem half (hne : p ≠ q) (hr : 0 < r) (hn : 0 < ‖normal (q-p) (z-p)‖) :
    π*r^2*dist p q/2 ≤ volume.real (side p q z r) := by
  let U := side p q z r
  have sub : piece {p,q} r {p,q} ⊆ (U ∪ flip (p+q) U) ∪ ties p q z := by
    rintro _ ⟨v,hv,u,⟨hu,a,ha⟩,rfl⟩
    have he := (ha p (by simp)).2.mpr (by simp)
    have hf := (ha q (by simp)).2.mpr (by simp)
    have he' := hf.trans he.symm
    rcases lt_trichotomy ⟪u,z⟫ ⟪u,p⟫ with h|h|h
    · exact Or.inl (Or.inl (outward hv hu he' h))
    · exact Or.inr (tied hv he' h)
    have hv' : p+q-v ∈ hull {p,q} := by
      rw [hull,coe_insert,coe_singleton,convexHull_pair,segment_eq_image'] at hv ⊢
      obtain ⟨b,hb,rfl⟩ := hv
      refine ⟨1-b,⟨by linarith [hb.2],by linarith [hb.1]⟩,?_⟩
      module
    left; right
    change -(v+u)+(p+q) ∈ U
    rw [show -(v+u)+(p+q) = (p+q-v)+(-u) by abel]
    exact outward hv' (by rwa [norm_neg]) (by simp [he']) (by simpa using h)
  have ht := ties_null hn
  have hv : volume U ≠ ⊤ := measure_ne_top_of_subset
    (piece_sub (by simp [labels] : ({p,q}:Finset Space) ∈ labels {p,q,z}))
    (parallel_compact _ _).measure_lt_top.ne
  have hf : volume (flip (p+q) U) ≠ ⊤ := by rwa [flipped]
  have he := (cylinder hne hr).trans ((measureReal_mono sub
    (measure_union_ne_top (measure_union_ne_top hv hf) (by rw [ht]; exact ENNReal.zero_ne_top))).trans
      (measureReal_union_le _ _))
  have hh := he.trans (add_le_add (measureReal_union_le _ _) le_rfl)
  simp only [measureReal_def,ht,ENNReal.toReal_zero,flipped] at hh
  change _ ≤ (volume U).toReal
  linarith only [hh]
end Liu.Link.Triangle

/-! ## Three — Configurations of one to three sites without local certificates -/
namespace Liu.Link.Triangle
open Tube
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

variable {p q z : Space} {r d : ℝ}

theorem subtotal (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z) (hr : 0 < r) :
    4*π*r^3/3 + (volume.real (side p q z r) + (volume.real (side p z q r) +
      (volume.real (side q z p r) + volume.real (block p q z r)))) ≤
      volume.real (parallel {p,q,z} r) := by
  let X : Finset Space := {p,q,z}
  let F : Finset (Finset Space) := {{p,q},{p,z},{q,z},X}
  have hp : p ∉ ({q,z} : Finset Space) := by simp [hpq,hpz]
  have hq : q ∉ ({p,z} : Finset Space) := by simp [hpq.symm,hqz]
  have hz : z ∉ ({p,q} : Finset Space) := by simp [hpz.symm,hqz.symm]
  have h₀ : {p,q} ≠ ({p,z}:Finset Space) := fun h => hq (h ▸ mem_insert_of_mem (mem_singleton_self q))
  have h₁ : {p,q} ≠ ({q,z}:Finset Space) := fun h => hp (h ▸ mem_insert_self _ _)
  have h₂ : {p,z} ≠ ({q,z}:Finset Space) := fun h => hp (h ▸ mem_insert_self _ _)
  have h₃ : {p,q} ≠ X := fun h => hz (h.symm ▸ (show z ∈ X by simp [X]))
  have h₄ : {p,z} ≠ X := fun h => hq (h.symm ▸ (show q ∈ X by simp [X]))
  have h₅ : {q,z} ≠ X := fun h => hp (h.symm ▸ (show p ∈ X by simp [X]))
  have he : F ⊆ faces X := by
    intro A h
    simp only [F,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|he <;> simp [*,faces,labels,X]
  rw [decomposition (by simp) hr]
  apply add_le_add_right
  have h := sum_le_sum_of_subset_of_nonneg (f := fun A => volume.real (piece X r A))
    he (fun _ _ _ => measureReal_nonneg)
  simp only [F,sum_insert (show ({p,q}:Finset Space) ∉ ({ {p,z},{q,z},X } : Finset (Finset Space))
    by simp [h₀,h₁,h₃]),sum_insert (show ({p,z}:Finset Space) ∉ ({ {q,z},X } : Finset (Finset Space))
    by simp [h₂,h₄]),sum_insert (show ({q,z}:Finset Space) ∉ ({X} : Finset (Finset Space))
    by simp [h₅]),sum_singleton] at h
  unfold side block
  rw [show ({p,z,q} : Finset Space) = X by unfold X; rw [show ({z,q}:Finset Space) = {q,z}
      from Finset.pair_comm ..],
    show ({q,z,p}:Finset Space) = X by unfold X; ext; simp; tauto]
  exact h

theorem enough (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
    (ha : 1 ≤ dist p q) (hb : 1 ≤ dist p z) (hc : 1 ≤ dist q z)
    (ha' : dist p q ≤ d) (hb' : dist p z ≤ d) (hc' : dist q z ≤ d)
    (hs : d+2 ≤ dist p q+dist p z+dist q z) (hd : d < 2) (hr : 0 < r) (hu : r ≤ 0.51) :
    B.chain 3 r ≤ volume.real (parallel {p,q,z} r) := by
  have h₀ : 0 < 0.85*(2-d) := by linarith
  have h₁ := altitude ha hb hc ha' hb' hc' hd
  have h₂ := altitude hb ha (by rwa [dist_comm z q] : 1 ≤ dist z q) hb' ha' (by rwa [dist_comm z q]) hd
  have h₃ := altitude hc (by rwa [dist_comm q p] : 1 ≤ dist q p)
    (by rwa [dist_comm z p] : 1 ≤ dist z p) hc' (by rwa [dist_comm q p]) (by rwa [dist_comm z p]) hd
  have h := (add_le_add le_rfl (add_le_add (half hpq hr (h₀.trans_le h₁))
    (add_le_add (half hpz hr (h₀.trans_le h₂)) (add_le_add (half hqz hr (h₀.trans_le h₃))
      ((mul_le_mul_of_nonneg_left h₁ hr.le).trans (prism hr (h₀.trans_le h₁))))))).trans
      (subtotal hpq hpz hqz hr)
  have hπ : π*r/2 ≤ 0.85 := by nlinarith [pi_lt_d6]
  have hv := mul_le_mul_of_nonneg_right hπ (show 0 ≤ r*(2-d) from
    mul_nonneg hr.le (by linarith))
  unfold B.chain
  norm_num
  linarith only [h,hv,mul_le_mul_of_nonneg_left hs (show 0 ≤ π*r^2 by positivity)]

end Liu.Link.Triangle

namespace Liu.Link
open Oler Real MeasureTheory Finset
variable {X : Finset Space} {r : ℝ}

theorem three_bound (hx : UnitSet X) (hn : X.card = 3) (hr : 0 < r) (hu : r ≤ 0.51) :
    B.chain X.card r ≤ volume.real (parallel X r) := by
  have sep (p) (hp : p ∈ X) (q) (hq : q ∈ X) (h : p ≠ q) : 1 ≤ dist p q := by
    rw [dist_eq_norm,← sq_le_sq₀ zero_le_one (norm_nonneg _),one_pow]
    exact hx hp hq h
  by_cases h : ∃ p ∈ X, ∃ q ∈ X, 2 ≤ dist p q
  · obtain ⟨p,hp,q,hq,hd⟩ := h
    exact long_segment (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)
      (by rw [hn]; norm_num; linarith) hr
  push Not at h
  obtain ⟨p,q,z,hpq,hpz,hqz,he⟩ := card_eq_three.mp hn
  have hp : p ∈ X := by simp [he]
  have hq : q ∈ X := by simp [he]
  have hz : z ∈ X := by simp [he]
  have ha := sep p hp q hq hpq
  have hb := sep p hp z hz hpz
  have hc := sep q hq z hz hqz
  let d := max (dist p q) (max (dist p z) (dist q z))
  have hd : d < 2 := max_lt (h p hp q hq) (max_lt (h p hp z hz) (h q hq z hz))
  rw [hn,he]
  exact Triangle.enough hpq hpz hqz ha hb hc (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    (by rw [← le_sub_iff_add_le]; exact max_le (by linarith) (max_le (by linarith) (by linarith)))
    hd hr hu

theorem up_to_three (hx : UnitSet X) (hne : X.Nonempty) (hn : X.card ≤ 3)
    (hr : 0 < r) (hu : r ≤ 0.51) : B.chain X.card r ≤ volume.real (parallel X r) := by
  by_cases h : X.card ≤ 2
  · exact small_card hx hne h hr
  exact three_bound hx (by omega) hr hu

theorem three_radii (hx : UnitSet X) (hne : X.Nonempty) (hn : X.card ≤ 3) (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/√2 < volume.real (parallel X r) := by
  by_cases h : X.card ≤ 2
  · exact Or.inl (small_card hx hne h hr)
  obtain ⟨a,ha,_⟩ := B.threshold_unique (card_pos.mpr hne)
  have hu : a < 0.51 := by
    apply B.threshold_upper (by omega) ha (by norm_num)
    rw [show X.card = 3 by omega]
    unfold B.chain
    norm_num
    linarith [B.density_bounds.1]
  obtain ⟨v,s,m,hv,hs,hm,he⟩ := steiner hne
  have h₁ := mul_le_mul_of_nonneg_left (up_to_three hx hne hn ha.1 hu.le) B.rho_pos.le
  rw [ha.2,he _ ha.1] at h₁
  rw [he r hr]
  exact B.all_radii hv hs hm ha h₁ r hr
end Liu.Link
