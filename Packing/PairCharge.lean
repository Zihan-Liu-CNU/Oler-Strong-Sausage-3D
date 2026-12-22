module

public import Packing.AngularScore

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace

/-!
## PairLoss — Loss on one side of a two-site cell

Axial slices fit in annuli in a common azimuthal cone. Integration gives J times the azimuth
divided by 4πρ.
-/
namespace Liu.Link.Loss
open Oler Oler.Local Oler.Power Oler.Power.Axial Oler.Edge Oler.Slicing
open MeasureTheory Real Metric Finset Flux
variable {e : Edge} {X : Finset Space} {A : Set Space} {r u : ℝ}

def start (e : Edge) (r : ℝ) := e.a*r/e.m - e.a
def width (e : Edge) (u : ℝ) := (e.m/e.a)*(u+e.a)

/-- Every off-axis point in the loss region lies in the left half-cone outside the radius-r tube. -/
def Outside (e : Edge) (X : Finset Space) (r : ℝ) (A : Set Space) : Prop :=
  ∀ u y, y ≠ (0:Plane) → loc (u,y) ∈ A →
    y ∈ C e X ∧ u ≤ 0 ∧ r < ‖y‖ ∧ ‖y‖ < width e u

theorem width_ge (e : Edge) (u r : ℝ) : r ≤ width e u ↔ start e r ≤ u := by
  have ha := ap e
  have hm := e.mpos
  rw [width,start,div_mul_eq_mul_div,le_div_iff₀ ha,sub_le_iff_le_add,div_le_iff₀ hm]
  ring_nf

theorem empty_slice (ho : Outside e X r A) (hu : u ∉ Set.Icc (start e r) 0) :
    area A u = 0 := by
  apply Axial.void
  intro y hy h
  obtain ⟨_,h₁,h₂,h₃⟩ := ho u y hy h
  exact hu ⟨(width_ge ..).mp (h₂.trans h₃).le,h₁⟩

theorem area_bound (ho : Outside e X r A) (hr : 0 ≤ r)
    (hu : u ∈ Set.Icc (start e r) 0) :
    area A u ≤ N e X * ((e.m/e.a)^2*(u+e.a)^2 - r^2) := by
  let D := C e X ∩ ball 0 (width e u)
  let B := ball (0:Plane) r
  have hw := (width_ge ..).mpr hu.1
  have hf : volume D ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_right measure_ball_lt_top.ne
  have hs : slice A u ≤ᵐ[volume] D \ B := by
    filter_upwards [nz] with y hy
    intro h
    obtain ⟨hc,_,hh,h₁⟩ := ho u y hy h
    exact ⟨⟨hc,by rwa [mem_ball,dist_zero_right]⟩,by rw [mem_ball,dist_zero_right]; exact hh.not_gt⟩
  have he : D ∩ B = C e X ∩ ball 0 r := by
    rw [show D = C e X ∩ ball 0 (width e u) from rfl,Set.inter_assoc,
      Set.inter_eq_self_of_subset_right (show B ⊆ ball 0 (width e u) from ball_subset_ball hw)]
  have h₁ := measureReal_inter_add_sdiff (μ := volume) (s := D)
    (show MeasurableSet B from measurableSet_ball) hf
  rw [he,cone_disk e X hr,show D = C e X ∩ ball 0 (width e u) from rfl,
    cone_disk e X (hr.trans hw)] at h₁
  have h₂ : area A u ≤ volume.real (D \ B) :=
    ENNReal.toReal_mono (measure_ne_top_of_subset Set.sdiff_subset hf) (measure_mono_ae hs)
  refine h₂.trans ?_
  rw [← mul_pow,← width]
  linarith only [h₁]

theorem radial_integral (e : Edge) (r : ℝ) :
    (∫ y in r..e.m, integrand e.m y) =
      (e.m^2-r^2)/2 - ((e.m^3-r^3)/3)/e.m := by
  have hh : integrand e.m = fun y => y - y^2/e.m := by
    funext y
    unfold integrand
    ring
  rw [hh,intervalIntegral.integral_sub (continuous_id'.intervalIntegrable ..)
    ((show Continuous (fun y : ℝ => y^2/e.m) by fun_prop).intervalIntegrable ..),
    intervalIntegral.integral_div,integral_pow,integral_id]
  norm_num

theorem volume_bound (ho : Outside e X r A) (hr : 0 ≤ r)
    (hm : MeasurableSet A) (hf : volume A ≠ ⊤) :
    volume.real A ≤ 2*N e X*e.a * ∫ y in r..max r e.m, integrand e.m y := by
  obtain ⟨hi,he⟩ := Slicing.integrate hm hf
  rw [← he,← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x => empty_slice (u := x) ho)]
  have ha := ap e
  have hp := e.mpos
  rcases le_or_gt r e.m with h|h
  · have hs : start e r ≤ 0 := by
      rw [start,sub_nonpos,div_le_iff₀ hp]
      gcongr
    rw [max_eq_right h,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs]
    let f := fun u : ℝ => N e X * ((e.m/e.a)^2*(u+e.a)^2 - r^2)
    have hc : Continuous f := by unfold f; fun_prop
    refine (intervalIntegral.integral_mono_on hs hi.intervalIntegrable
      (hc.intervalIntegrable ..) (fun u hu => area_bound ho hr hu)).trans_eq ?_
    unfold f
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      ((show Continuous (fun u : ℝ => (e.m/e.a)^2*(u+e.a)^2) by fun_prop).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x : ℝ => x^2),integral_pow,
      intervalIntegral.integral_const,smul_eq_mul,radial_integral,start]
    norm_num
    field_simp
    ring
  have hs : 0 < start e r := by
    rw [start,sub_pos,lt_div_iff₀ hp]
    exact mul_lt_mul_of_pos_left h ha
  simp [Set.Icc_eq_empty_of_lt hs,max_eq_left h.le]

end Liu.Link.Loss

/-!
## PairCharge — Short-edge deductions on the power diagram

The nearest-endpoint half is u ≤ 0. Points within r of the axis stay in the parallel body.
-/
namespace Liu.Link.Loss
open Oler Oler.Local Oler.Power Oler.Power.Axial Oler.Edge
open MeasureTheory Real Metric Finset Flux Sector

variable {X : Finset Space} {p q : Space} {c : Index X} {r u : ℝ}

theorem along (D : Wheel X p q) (hu : |u| ≤ D.F.e.a) :
    (align D.F).symm (loc (u,0)) ∈ Tube.hull X := by
  let e := D.F.e
  let f := align D.F
  have hh : loc (u,0) ∈ f '' Tube.hull X := by
    have hf : f '' Tube.hull X = convexHull ℝ (f '' (X : Set Space)) :=
      f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _
    rw [hf]
    have hl : L e ∈ convexHull ℝ (f '' (X : Set Space)) :=
      subset_convexHull ℝ _ ⟨p,D.left,align_left D.F⟩
    have hr : H e ∈ convexHull ℝ (f '' (X : Set Space)) :=
      subset_convexHull ℝ _ ⟨q,D.right,align_right D.F⟩
    have ha := ap e
    have ht : (u+e.a)/(2*e.a) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith [(abs_le.mp hu).1]) (by positivity),
       (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp hu).2])⟩
    have h := (convex_convexHull ℝ (f '' (X : Set Space))).add_smul_mem hl
      (y := H e-L e) (by rwa [add_sub_cancel]) ht
    rw [L,H,left,right,ls,lm,la,sub_zero,smul_zero,add_zero,
      show -e.a+(u+e.a)/(2*e.a)*(e.a- -e.a) = u by field_simp; ring] at h
    exact h
  obtain ⟨x,hx,h⟩ := hh
  rw [← h]
  simpa [f] using hx

theorem transformed (D : Wheel X p q) (hc : idx X c = two p q) :
    Outside D.F.e (X.image (align D.F)) r ((align D.F).symm ⁻¹' debit X r c p) := by
  let f := align D.F
  let e := D.F.e
  have hk : act f (two p q) = two (L e) (H e) := by
    simp [act,two,f,align_left,align_right,L,H,e]
  have hg : Good e (X.image f) := ⟨Circular.unit_image D.unit f,hk ▸ D.pair.iso f⟩
  intro u y hy h
  let x := f.symm (loc (u,y))
  have he : f x = loc (u,y) := f.apply_symm_apply _
  have hin : x ∈ body X (idx X c) := h.1.1
  rw [hc] at hin
  have hi := D.pair.mem_body f D.unit hin
  rw [hk,he] at hi
  obtain ⟨hC,hk'⟩ := (mem_K (u := u) hg hy).mp hi
  have ha := ap e
  have hu : |u| ≤ e.a := (div_le_one ha).mp
    (by linarith only [hk',div_nonneg (norm_nonneg y) e.mpos.le])
  have hl : u ≤ 0 := by
    have hh : dist x p ≤ dist x q := h.2.2 q (by simp [points,hc,two])
    rw [← f.dist_eq x p,← f.dist_eq x q,he,show f p = L e from align_left D.F,
      show f q = H e from align_right D.F] at hh
    have h' := pow_le_pow_left₀ dist_nonneg hh 2
    rw [dist_eq_norm,dist_eq_norm,L,H,loc_sq,loc_sq,d2,d2,left,right] at h'
    dsimp only at h'
    exact nonpos_of_mul_nonpos_left (by linarith only [h'] : u*e.a ≤ 0) ha
  refine ⟨hC,hl,?_,?_⟩
  · by_contra! hle
    apply h.1.2
    apply ball_in_parallel (along D hu)
    change dist (f.symm (loc (u,y))) (f.symm (loc (u,0))) ≤ r
    rw [f.symm.dist_eq,dist_eq_norm,ls,sub_self,sub_zero]
    have hh : ‖loc (0,y)‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [Rays.loc_norm]; ring)
    rwa [hh]
  · rw [abs_of_nonpos hl] at hk'
    have h' : ‖y‖ < (1- -u/e.a)*e.m := (div_lt_iff₀ e.mpos).mp (by linarith)
    change ‖y‖ < width e u
    convert h' using 1
    unfold width
    field_simp
    ring

theorem height_eq (e : Edge) : Flux.h (2*e.a) = e.m := by
  rw [Flux.h,R_sq,show (1:ℝ)/2-(2*e.a)^2/4 = e.m^2 by linarith [e.radii],
    sqrt_sq e.mpos.le]

theorem debit_bound (D : Wheel X p q) (hc : idx X c = two p q) (hr : 0 ≤ r) :
    4*π*B.rho * volume.real (debit X r c p) ≤
      theta X (two p q) p q * J r ‖p-q‖ := by
  let f := align D.F
  let e := D.F.e
  have hm : MeasurableSet (debit X r c p) :=
    ((body_measurable D.unit _).diff (parallel_compact X r).measurableSet).inter
      (Cells.cell_compact _ _).measurableSet
  have hf : volume (debit X r c p) ≠ ⊤ := measure_ne_top_of_subset
    Set.inter_subset_right (Cells.cell_compact _ _).measure_lt_top.ne
  have h₁ := volume_bound (transformed D hc (r := r)) hr ((vol_iso f.symm).measurable hm)
    (by rw [(vol_iso f.symm).measure_preimage hm.nullMeasurableSet]; exact hf)
  rw [(vol_iso f.symm).measureReal_preimage hm.nullMeasurableSet] at h₁
  have hk : act f (two p q) = two (L e) (H e) := by
    simp [act,two,f,align_left,align_right,L,H,e]
  have hg : Good e (X.image f) := ⟨Circular.unit_image D.unit f,hk ▸ D.pair.iso f⟩
  have ht := D.pair.theta_iso f D.unit (by simp [two]) (by simp [two]) (frame_ne D.F)
  rw [hk,show f p = L e from align_left D.F,show f q = H e from align_right D.F,
    theta_value hg] at ht
  refine (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by positivity) B.rho_pos.le)).trans_eq ?_
  rw [← ht,axis_length D.F,J,height_eq]
  dsimp [e,f]
  ring

/-- Halve the two-site score and express it per radian. -/
theorem sector_g (e : Edge) (t : ℝ) :
    4*π*(e.sector t / 2) = t * Flux.g (2*e.a) := by
  have hr : 1/R = 2*R := (div_eq_iff Power.Rpos.ne').mpr (by linarith [R_sq])
  have h₁ : e.a / R = R*(2*e.a) := by
    rw [div_eq_mul_one_div,hr]; ring
  have h₂ : 2-(2*e.a)^2 = 4*e.m^2 := by linarith [e.radii]
  rw [sector,Flux.g,h₁,h₂,A₀]
  change _ = t * (rho*π/12 * _ * _ - _ + _)
  field_simp
  ring

theorem given (hx : UnitSet X) (D : Wheel X p q) (hc : idx X c = two p q)
    (hr : 0 ≤ r) (hl : ‖p-q‖ ≤ 1.10) :
    theta X (two p q) p q * (Flux.g ‖p-q‖ - J r ‖p-q‖) ≤ 4*π * give hx r c p := by
  have hn : ¬ Bump.critical Marchal.hminus (2*D.F.e.a) := by
    intro h
    linarith [h.1,Marchal.bounds.1,axis_length D.F]
  have hh : (mesh X hx).crit c = ∅ := by
    change critical (idx X c).1 = ∅
    rw [hc]
    exact D.pair_set.trans (ite_eq_right hn)
  have he : points X c = {p,q} := by rw [points,hc]; rfl
  have he' : 4*π*(D.F.e.sector (theta X (two p q) p q) / 2) =
      theta X (two p q) p q * Flux.g ‖p-q‖ := by rw [axis_length D.F,sector_g]
  rw [give,he,ite_eq_left (mem_insert_self _ _),card_pair (frame_ne D.F),Nat.cast_ofNat,
    pool,hh,ite_eq_right Finset.not_nonempty_empty,score_eq,hc,pair_formula D]
  change _ ≤ 4*π*(_ - B.rho * _)
  linarith only [he',debit_bound D hc hr]

def nearby (X : Finset Space) (p : Space) :=
  (X.erase p).filter fun q => ‖p-q‖ ≤ 1.10

def charge (X : Finset Space) (r : ℝ) (p : Space) :=
  (∑ q ∈ nearby X p, theta X (two p q) p q * (Flux.g ‖p-q‖ - J r ‖p-q‖)) / (4*π)

theorem exists_wheel (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ nearby X p) :
    Nonempty (Wheel X p q) := by
  obtain ⟨h,h₁⟩ := mem_filter.mp hq
  obtain ⟨hn,hq⟩ := mem_erase.mp h
  exact wheel_exists hx hp hq hn.symm (by linarith [rRange.1])

theorem pair_info (hx : UnitSet X) (hc : c ∈ shortPairs X p) :
    ∃ q ∈ nearby X p, idx X c = two p q := by
  obtain ⟨hm,hh⟩ := mem_filter.mp hc
  obtain ⟨hs,hp⟩ := (mem_filter.mp hm).2
  obtain ⟨q,hn,hq⟩ : ∃ q, p ≠ q ∧ points X c = {p,q} := by
    obtain ⟨a,b,hn,he⟩ := card_eq_two.mp hh
    rw [he,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact ⟨b,hn,he⟩
    · exact ⟨a,hn.symm,he.trans (pair_comm ..)⟩
  have hv := idx_valid hx c
  have hi : q ∈ points X c := by simp [hq]
  refine ⟨q,mem_filter.mpr ⟨mem_erase.mpr ⟨hn.symm,hv.data.1 hi⟩,hs.2 p hp q hi⟩,?_⟩
  unfold points at hq hh
  generalize idx X c = k at hv hq hh ⊢
  obtain ⟨s,_|w⟩ := k
  · exact congrArg (fun t => (t,none)) hq
  have ht := (Power.Cell.data hv).2.1
  change 3 ≤ s.card at ht
  change s.card = 2 at hh
  omega

theorem charge_le (hx : UnitSet X) (hp : p ∈ X) (hr : 0 ≤ r) :
    charge X r p ≤ pairSum hx r p := by
  have h (q : Space) (hq : q ∈ nearby X p) : ∃ c : Index X, idx X c = two p q :=
    (exists_wheel hx hp hq).some.pair.index hx
  choose f hf using h
  rw [charge,div_le_iff₀ (by positivity),mul_comm,pairSum,mul_sum]
  rw [← sum_attach (nearby X p)]
  refine le_trans (b := ∑ q ∈ (nearby X p).attach, 4*π * give hx r (f q q.property) p) ?_ ?_
  · exact sum_le_sum fun q _ => given hx (exists_wheel hx hp q.property).some
      (hf q q.property) hr (mem_filter.mp q.property).2
  refine le_of_eq (sum_bij (fun q _ => f q q.property) ?_ ?_ ?_ (fun _ _ => rfl))
  · rintro ⟨q,hq⟩ _
    change f q hq ∈ shortPairs X p
    have he : points X (f q hq) = {p,q} := by rw [points,hf]; rfl
    have hn := (mem_erase.mp (mem_filter.mp hq).1).1.symm
    rw [shortPairs,mem_filter,retained,mem_filter,he,card_pair hn]
    refine ⟨⟨mem_univ _,⟨(card_pair hn).le,?_⟩,mem_insert_self ..⟩,rfl⟩
    intro x hx' y hy
    simp only [mem_insert,mem_singleton] at hx' hy
    rcases hx' with rfl|rfl <;> rcases hy with rfl|rfl
    · norm_num
    · exact (mem_filter.mp hq).2
    · rw [norm_sub_rev]; exact (mem_filter.mp hq).2
    · norm_num
  · rintro ⟨q,hq⟩ _ ⟨z,hz⟩ _ he
    apply Subtype.ext
    change q = z
    have hh : ({p,q} : Finset Space) = {p,z} :=
      congrArg Prod.fst ((hf q hq).symm.trans ((congrArg (idx X) he).trans (hf z hz)))
    have hm : q ∈ ({p,z} : Finset Space) := hh ▸ (show q ∈ ({p,q} : Finset Space) by simp)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (mem_erase.mp (mem_filter.mp hq).1).1)
  · intro c hc
    obtain ⟨q,hq,he⟩ := pair_info hx hc
    exact ⟨⟨q,hq⟩,mem_attach _ _,idx_inj X ((hf _ hq).trans he.symm)⟩

end Liu.Link.Loss
