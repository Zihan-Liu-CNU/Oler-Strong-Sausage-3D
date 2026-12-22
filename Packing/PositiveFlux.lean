module

public import Packing.LightPayment

/-!
## SphericalField — Pointwise spherical divergence and interface flux in Section 8

Choose the unit normal as the first frame vector and take the trace over the two tangential
directions.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.Flux
open Oler Real

def Y (G : ℝ → ℝ) (v u : Space) : Space :=
  (G ⟪u,v⟫ / (1-⟪u,v⟫^2)) • (v - ⟪u,v⟫ • u)

variable {v u w : Space} {G : ℝ → ℝ} {g t : ℝ}

theorem Y_tangent (hu : ‖u‖ = 1) : ⟪Y G v u,u⟫ = 0 := by
  rw [Y,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hu,real_inner_comm u v]
  ring

theorem Y_norm (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ⟪u,v⟫ = t)
    (ht : 0 < 1-t^2) (hg : 0 ≤ G t) : ‖Y G v u‖ = G t / √(1-t^2) := by
  have hh : ‖v-t • u‖ = √(1-t^2) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _),norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,hu,hv,real_inner_smul_right,real_inner_comm u v,he,sq_sqrt ht.le]
    ring
  rw [Y,he,norm_smul,hh,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hg ht.le)]
  have hp := sqrt_pos.mpr ht
  field_simp
  rw [sq_sqrt ht.le]

theorem interface (he : ⟪u,v⟫ = t) (he' : ⟪u,w⟫ = t) (ht : 0 < 1-t^2)
    (hg : 0 ≤ G t) : ⟪Y G v u,w-v⟫ + ⟪Y G w u,v-w⟫ ≤ 0 := by
  rw [show v-w = -(w-v) by abel,inner_neg_right,← sub_eq_add_neg,← inner_sub_left,
    Y,Y,he,he',← smul_sub,sub_sub_sub_cancel_right,real_inner_smul_left,
    show v-w = -(w-v) by abel,inner_neg_left,real_inner_self_eq_norm_sq]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hg ht.le) (neg_nonpos.mpr (sq_nonneg _))

def tangentTrace (G : ℝ → ℝ) (v u w : Space) :=
  deriv (fun s : ℝ => ⟪Y G v (u+s • w),w⟫) 0

theorem tangent_derivative (hw : ‖w‖ = 1) (ho : ⟪u,w⟫ = 0) (he : ⟪u,v⟫ = t)
    (ht : 0 < 1-t^2) (hg : HasDerivAt G g t) :
    HasDerivAt (fun s : ℝ => ⟪Y G v (u+s • w),w⟫)
      (((g*(1-t^2)+2*t*G t)/(1-t^2)^2)*⟪w,v⟫^2 - (G t/(1-t^2))*t) 0 := by
  let x := fun s : ℝ => t+s*⟪w,v⟫
  have hx : HasDerivAt x ⟪w,v⟫ 0 := by
    simpa [x] using ((hasDerivAt_id' (0:ℝ)).mul_const ⟪w,v⟫).const_add t
  have h₀ : x 0 = t := by simp [x]
  have hh := (show HasDerivAt G g (x 0) from h₀.symm ▸ hg).comp 0 hx
  have hd := (hx.pow 2).const_sub 1
  have hn : 1-x 0^2 ≠ 0 := by rw [h₀]; exact ht.ne'
  have heq : (fun s : ℝ => ⟪Y G v (u+s • w),w⟫) =
      fun s => G (x s)/(1-x s^2)*(⟪w,v⟫-x s*s) := by
    funext s
    rw [Y,inner_add_left,real_inner_smul_left,he,real_inner_smul_left,inner_sub_left,
      real_inner_smul_left,inner_add_left,real_inner_smul_left,ho,real_inner_self_eq_norm_sq,
      hw,real_inner_comm w v]
    simp [x]
  rw [heq]
  apply ((hh.div hd hn).mul ((hx.mul (hasDerivAt_id' (0:ℝ))).const_sub ⟪w,v⟫)).congr_deriv
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.div_apply,Function.comp_apply,h₀]
  ring

theorem spherical_divergence (e : OrthonormalBasis (Fin 3) ℝ Space) (hv : ‖v‖ = 1)
    (he : ⟪e 0,v⟫ = t) (ht : 0 < 1-t^2) (hg : HasDerivAt G g t) :
    tangentTrace G v (e 0) (e 1) + tangentTrace G v (e 0) (e 2) = g := by
  have hn := e.orthonormal
  have hh := e.sum_inner_mul_inner v v
  rw [Fin.sum_univ_three,real_inner_self_eq_norm_sq,hv,real_inner_comm (e 0) v,
    real_inner_comm (e 1) v,real_inner_comm (e 2) v,he] at hh
  have hsq : ⟪e 1,v⟫^2 + ⟪e 2,v⟫^2 = 1-t^2 := by linarith only [hh]
  rw [tangentTrace,tangentTrace,
    (tangent_derivative (hn.1 1) (hn.inner_eq_zero (by decide)) he ht hg).deriv,
    (tangent_derivative (hn.1 2) (hn.inner_eq_zero (by decide)) he ht hg).deriv,
    sub_add_sub_comm,← mul_add,hsq]
  field_simp
  ring

end Liu.Link.Flux
end
end

/-! ## FluxDerivative — Derivatives of H and F and a flux bound per unit azimuth on the boundary arcs -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Link.Flux
open Oler Oler.Power Real Filter

variable {r t l : ℝ} {u v n : Space}

theorem derivH (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0 ≤ t)
    (he : t ≤ endPoint r) : HasDerivAt (H r) (factorR r - P r t) t := by
  have hpos : 0 < 1-t^2 := by nlinarith [(interval hr hu).2]
  have hsq := sqrt_pos.mpr hpos
  have hs : HasDerivAt (fun x : ℝ => √(1-x^2)) (-(2*t)/(2*√(1-t^2))) t := by
    simpa using (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt hpos.ne'
  have h := ((hasDerivAt_id' t).const_mul (4*r)).div (hs.const_mul 3)
    (show 3*√(1-t^2) ≠ 0 by positivity)
  apply (((hasDerivAt_id' t).sub h).const_mul (factorR r)).congr_deriv
  rw [P,length,min_eq_left he]
  unfold factorR
  field_simp
  linarith only [congrArg (fun z => z*(B.rho*r^3)) (sq_sqrt hpos.le)]

theorem derivRaw (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0 ≤ t)
    (he : t ≤ endPoint r) : HasDerivAt (raw r) (A₀ - P r t) t := by
  have h := ((hasDerivAt_id' t).const_sub 1).const_mul (A₀-factorR r)
  exact (((derivH hr hu ht he).sub h).add_const (2*b)).congr_deriv (by ring)

theorem high_density (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (he : endPoint r ≤ t) :
    P r t = D₀ := by
  rw [P,saturated hr hu he,D₀,show B.rho = rho from rfl,
    pow_succ,R_sq,show R = rho/2 from rfl]
  linarith only [congrArg (· * π) rho_sq]

theorem derivField (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0 ≤ t)
    (he : t ≠ endPoint r) : HasDerivAt (field r) (A₀ - P r t) t := by
  rcases he.lt_or_gt with h|h
  · apply (derivRaw hr hu ht h.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    exact ite_eq_left (le_of_lt hx)
  rw [high_density hr hu h.le]
  have hd := (((hasDerivAt_id' t).sub_const (endPoint r)).const_mul
    (A₀-D₀)).const_add (raw r (endPoint r))
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with x hx
  exact ite_eq_right (not_le.mpr hx)

theorem divH (e : OrthonormalBasis (Fin 3) ℝ Space) (hv : ‖v‖ = 1)
    (he : ⟪e 0,v⟫ = t) (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0 ≤ t)
    (hl : t ≤ 0.521) :
    tangentTrace (H r) v (e 0) (e 1) + tangentTrace (H r) v (e 0) (e 2) =
      factorR r - P r t :=
  spherical_divergence e hv he (by nlinarith) (derivH hr hu ht
    (by linarith [(interval hr hu).1,rRange.1]))

theorem divF (e : OrthonormalBasis (Fin 3) ℝ Space) (hv : ‖v‖ = 1)
    (he : ⟪e 0,v⟫ = t) (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0 ≤ t)
    (hl : t < 1) (hn : t ≠ endPoint r) :
    tangentTrace (field r) v (e 0) (e 1) + tangentTrace (field r) v (e 0) (e 2) =
      A₀ - P r t :=
  spherical_divergence e hv he (by nlinarith) (derivField hr hu ht hn)

def positivePart (r t : ℝ) := max 0 (field r t)

theorem arc_cost (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (hv : ‖v‖ = 1) (hx : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (he : ⟪u,v⟫ = t) (ht : t < 1) (ha : 1 ≤ l) (hb : R*l ≤ t) :
    ⟪Y (positivePart r) v u,n⟫ * √(1-(R*l)^2) ≤
      if l ≤ 1.10 then g l - J r l else 0 := by
  have hl : R ≤ R*l := le_mul_of_one_le_right Rpos.le ha
  have hR := hl.trans hb
  have h₁ : 0 < 1-t^2 := by nlinarith [Rpos]
  have hh := real_inner_le_norm (Y (positivePart r) v u) n
  rw [hn,mul_one,Y_norm hx hv he h₁ (show 0 ≤ positivePart r t from le_max_left _ _)] at hh
  have h₂ := mul_le_mul_of_nonneg_right hh (sqrt_nonneg (1-(R*l)^2))
  apply h₂.trans
  split
  next h =>
    have hi : √(1-(R*l)^2) ≤ R := by
      apply le_trans _ root_R.le
      apply sqrt_le_sqrt
      nlinarith [Rpos]
    have hj := ratio hr hu hR ht
    have heq : field r R = unitValue r := by rw [field,ite_eq_left (interval hr hu).1.le,unit_raw]
    rw [root_R,heq] at hj
    have hm := mul_le_mul hj hi (sqrt_nonneg _) (div_nonneg
      (by linarith [(unit_bounds hr hu).1]) Rpos.le)
    rw [div_mul_cancel₀ _ Rpos.ne'] at hm
    exact hm.trans (by linarith [short_edge hr (by linarith) ha h])
  next h =>
    have hf : field r t ≤ 0 := by
      have he' := mul_lt_mul_of_pos_left (lt_of_not_ge h) Rpos
      linarith [linear_upper hr hu hR ht,(unit_bounds hr hu).2,rRange.1]
    simp [positivePart,max_eq_left hf]

end Liu.Link.Flux
end
end

/-!
## PositiveFlux — Lower divergence bound for truncated flux

Density monotonicity gives at most one zero of F in [c,1). Away from two null latitude circles, the
positive part satisfies the divergence inequality pointwise.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Link.Flux
open Oler Oler.Power Oler.Rays Real Filter MeasureTheory

variable {r x y t : ℝ} {v : Space}

theorem H_nonnegative (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0 ≤ t) (hl : t ≤ 0.521) :
    0 ≤ H r t := by
  have hs : 0.8 < √(1-t^2) := (lt_sqrt (by norm_num)).mpr (by nlinarith)
  have ha : 0 < factorR r := by
    have := B.rho_pos
    have : 0 < r := by linarith [B.rStar_bounds.1]
    unfold factorR
    positivity
  apply mul_nonneg ha.le
  rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < 3*√(1-t^2))]
  nlinarith

theorem density_mono (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (hx : 0 ≤ x) (h : x ≤ y) :
    P r x ≤ P r y := by
  have hl : 0 < r := by linarith [B.rStar_bounds.1]
  have hn := (interval hr hu).1
  have ht : 0 ≤ min x (endPoint r) := le_min hx (Rpos.le.trans hn.le)
  have hi := min_le_min_right (endPoint r) h
  have hm := (min_le_right y (endPoint r)).trans (interval hr hu).2.le
  have hs : 0 < √(1-(min y (endPoint r))^2) := sqrt_pos.mpr (by nlinarith)
  have hp := B.rho_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (length_bounds hr hu hx).1.le
  exact div_le_div_of_nonneg_left hl.le hs (sqrt_le_sqrt (by nlinarith))

theorem field_cont (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0 ≤ t) :
    ContinuousAt (field r) t := by
  have he : field r = fun x => raw r (min x (endPoint r)) +
      (A₀-D₀)*(x-min x (endPoint r)) := by
    funext x
    unfold field
    split
    next h => simp [min_eq_left h]
    next h => rw [min_eq_right (le_of_not_ge h)]
  rw [he]
  have hd := (derivRaw hr hu (le_min ht (Rpos.le.trans (interval hr hu).1.le))
    (min_le_right _ _)).continuousAt
  have hc : ContinuousAt (fun x => raw r (min x (endPoint r))) t := by
    apply ContinuousAt.comp (f := fun x => min x (endPoint r)) hd
    fun_prop
  exact hc.add (show ContinuousAt (fun x => (A₀-D₀)*(x-min x (endPoint r))) t by fun_prop)

theorem field_chord (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (hx : 0 ≤ x) (h : x ≤ y) :
    (A₀-P r y)*(y-x) ≤ field r y-field r x ∧
      field r y-field r x ≤ (A₀-P r x)*(y-x) := by
  have hc : ContinuousOn (field r) (Set.Icc x y) :=
    fun _ ht => (field_cont hr hu (hx.trans ht.1)).continuousWithinAt
  constructor
  · have ha := Caps.piecewise (f := fun z => field r z - (A₀-P r y)*z)
      (a := x) (b := y) {endPoint r} (hc.sub (by fun_prop)) (by
        intro z hz he
        refine ⟨_,(derivField hr hu (hx.trans hz.1.le) (by simpa using he)).sub
          (show HasDerivAt (fun w => (A₀-P r y)*w) (A₀-P r y) z by
            simpa using (hasDerivAt_id' z).const_mul (A₀-P r y)),?_⟩
        linarith [density_mono hr hu (hx.trans hz.1.le) hz.2.le])
    linarith only [ha.resolve_right (not_lt.mpr h)]
  have ha := Caps.piecewise (f := fun z => (A₀-P r x)*z - field r z)
    (a := x) (b := y) {endPoint r} ((show ContinuousOn (fun z => (A₀-P r x)*z)
      (Set.Icc x y) by fun_prop).sub hc) (by
      intro z hz he
      refine ⟨_,(show HasDerivAt (fun w => (A₀-P r x)*w) (A₀-P r x) z by
          simpa using (hasDerivAt_id' z).const_mul (A₀-P r x)).sub
        (derivField hr hu (hx.trans hz.1.le) (by simpa using he)),?_⟩
      linarith [density_mono hr hu hx hz.1.le])
  linarith only [ha.resolve_right (not_lt.mpr h)]

theorem clipped_slope (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0.521 ≤ t)
    (he : field r t ≤ 0) : A₀ - P r t < 0 := by
  by_contra! hh
  linarith only [(field_chord hr hu (by norm_num) ht).1,
    mul_nonneg hh (sub_nonneg.mpr ht),positive hr hu,he]

theorem root_unique (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (hx : 0.521 ≤ x) (hy : 0.521 ≤ y)
    (he : field r x = 0) (hf : field r y = 0) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · linarith only [he,hf,(field_chord hr hu (by linarith) h.le).2,
      mul_neg_of_neg_of_pos (clipped_slope hr hu hx he.le) (sub_pos.mpr h)]
  · exact h
  linarith only [he,hf,(field_chord hr hu (by linarith) h.le).2,
    mul_neg_of_neg_of_pos (clipped_slope hr hu hy hf.le) (sub_pos.mpr h)]

theorem clipped_deriv (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0.521 ≤ t)
    (hn : t ≠ endPoint r) (he : field r t ≠ 0) :
    ∃ g, HasDerivAt (positivePart r) g t ∧ A₀-P r t ≤ g := by
  have hc := field_cont hr hu (show 0 ≤ t by linarith)
  rcases he.lt_or_gt with h|h
  · refine ⟨0,(hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_,
      (clipped_slope hr hu ht h.le).le⟩
    filter_upwards [hc.eventually_lt continuousAt_const h] with z hz
    exact max_eq_left hz.le
  refine ⟨_,(derivField hr hu (by linarith) hn).congr_of_eventuallyEq ?_,le_rfl⟩
  filter_upwards [continuousAt_const.eventually_lt hc h] with z hz
  exact max_eq_right hz.le

theorem divF_positive_ae (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (hv : ‖v‖ = 1) :
    ∀ᵐ u : Space ∂angular, 0.521 ≤ ⟪u,v⟫ → ⟪u,v⟫ < 1 →
      ∀ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = u →
      A₀ - P r ⟪u,v⟫ ≤ tangentTrace (positivePart r) v u (e 1) +
        tangentTrace (positivePart r) v u (e 2) := by
  have hn : ∀ᵐ u : Space ∂angular, 0.521 ≤ ⟪u,v⟫ → ⟪u,v⟫ < 1 → field r ⟪u,v⟫ ≠ 0 := by
    by_cases h : ∃ t : ℝ, 0.521 ≤ t ∧ t < 1 ∧ field r t = 0
    · obtain ⟨t,ht,ht',he⟩ := h
      filter_upwards [circle_null hv (by linarith : 0 ≤ t) ht'] with u hh
      exact fun hx _ hx' => hh (root_unique hr hu hx ht hx' he)
    exact Eventually.of_forall fun _ hx hx' he => h ⟨_,hx,hx',he⟩
  obtain ⟨ha,hb⟩ := interval hr hu
  filter_upwards [hn,circle_null hv (Rpos.le.trans ha.le) (show endPoint r < 1 by linarith)]
    with u h he
  intro ht hl e he'
  obtain ⟨g,hg,hl'⟩ := clipped_deriv hr hu ht he (h ht hl)
  have hi := spherical_divergence e hv (congrArg (fun w => ⟪w,v⟫) he') (by nlinarith) hg
  rw [he'] at hi
  exact hl'.trans_eq hi.symm

end Liu.Link.Flux
end
end
