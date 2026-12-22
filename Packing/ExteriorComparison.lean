module

public import Packing.Rays

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

/-! ## CapComparison — Piecewise differential comparison from (8.6) to Lemma 8.1 with finitely many exceptional radii -/
namespace Liu.Link.Caps
open Real Set

theorem piecewise {f : ℝ → ℝ} {a b : ℝ} (E : Finset ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ E → ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b ∨ b < a := by
  by_cases h : b < a
  · exact .inr h
  left
  have hab := le_of_not_gt h
  clear h
  induction E using Finset.induction_on generalizing a b with
  | empty =>
    have hm : MonotoneOn f (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
      · rw [interior_Icc]
        intro x hx
        obtain ⟨d,h,_⟩ := hd x hx (by simp)
        exact h.differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro x hx
      obtain ⟨d,h,hh⟩ := hd x hx (by simp)
      rwa [h.deriv]
    exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | @insert z s _ ih =>
    by_cases hz : z ∈ Ioo a b
    · have ha : f a ≤ f z := by
        apply ih (hf.mono (Icc_subset_Icc le_rfl hz.2.le)) _ hz.1.le
        intro x hx he
        exact hd x ⟨hx.1,hx.2.trans hz.2⟩ (by simp [hx.2.ne,he])
      apply ha.trans
      apply ih (hf.mono (Icc_subset_Icc hz.1.le le_rfl)) _ hz.2.le
      intro x hx he
      exact hd x ⟨hz.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',he])
    apply ih hf _ hab
    intro x hx he
    exact hd x hx (by simp [show x ≠ z from fun h => hz (h ▸ hx),he])

/-- Input from (8.6) when the Euler characteristic is at most N. -/
structure Variation (A P : ℝ → ℝ) (l r N : ℝ) (E : Finset ℝ) : Prop where
  area : ContinuousOn A (Icc l r)
  perimeter : ContinuousOn P (Icc l r)
  regular : ∀ x ∈ Ioo l r, x ∉ E → HasDerivAt A (P x) x ∧
    ∃ d, HasDerivAt P d x ∧ d ≤ 2*π*N - A x

variable {A P : ℝ → ℝ} {l r N k : ℝ} {E : Finset ℝ}

theorem variation_step (h : Variation A P l r N E) (hl : l ≤ r) (hu : r-l ≤ π) :
    A l - 2*π*N ≤ (A r-2*π*N)*cos (r-l) - P r*sin (r-l) := by
  let f := fun x => (A x-2*π*N)*cos (x-l) - P x*sin (x-l)
  have hf : ContinuousOn f (Icc l r) := by
    unfold f
    exact ((h.area.sub continuousOn_const).mul (by fun_prop)).sub
      (h.perimeter.mul (by fun_prop))
  have hd : ∀ x ∈ Ioo l r, x ∉ E → ∃ d, HasDerivAt f d x ∧ 0 ≤ d := by
    intro x hx he
    obtain ⟨ha,d,hp,hu'⟩ := h.regular x hx he
    have hh : HasDerivAt (fun x => x-l) 1 x := (hasDerivAt_id' x).sub_const l
    refine ⟨(2*π*N-A x-d)*sin (x-l),?_,mul_nonneg (by linarith)
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.1.le) (by linarith [hx.2]))⟩
    exact ((((ha.sub_const _).mul hh.cos).sub (hp.mul hh.sin))).congr_deriv (by ring)
  simpa [f] using (piecewise E hf hd).resolve_right (not_lt.mpr hl)

theorem lemma81 (h : Variation A P (r-arctan k) r N E) (hk : 0 ≤ k) :
    2*π*N + √(1+k^2) * (A (r-arctan k) - 2*π*N) ≤ A r - k*P r := by
  have ha := arctan_nonneg.mpr hk
  have hb := arctan_lt_pi_div_two k
  have hh := variation_step h (by linarith) (by linarith [pi_pos])
  rw [show r-(r-arctan k) = arctan k by ring,cos_arctan,sin_arctan] at hh
  have hs : 0 < √(1+k^2) := by positivity
  field_simp at hh
  linarith

theorem lemma81_sum {ι : Type} (I : Finset ι) (a : ι → ℝ)
    (h : Variation A P (r-arctan k) r I.card E) (hk : 0 ≤ k)
    (hs : A (r-arctan k) = ∑ i ∈ I, a i) :
    (∑ i ∈ I, (2*π + √(1+k^2)*(a i-2*π))) ≤ A r - k*P r := by
  have hh := lemma81 h hk
  rw [hs] at hh
  rw [Finset.sum_add_distrib,← Finset.mul_sum _ _ (√(1+k^2)),Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul]
  simpa only [mul_comm (2*π)] using hh

end Liu.Link.Caps

/-!
## SineComparison — One-dimensional comparison in Lemma 10.1

Use sin s as a positive solution. The area need only be continuous at the right endpoint. The
second derivative may have finitely many exceptional points.
-/
namespace Liu.Link.Caps
open Real Set

variable {f D : ℝ → ℝ} {l r : ℝ}
def wronskian (f D : ℝ → ℝ) (x : ℝ) := D x * sin x - f x * cos x

theorem sine_comparison (hl : 0 < l) (hu : r < π) (hlr : l < r)
    (h₁ : f l = 0) (h₂ : f r ≤ 0) (hf : ContinuousOn f (Icc l r))
    (hd : ContinuousOn D (Ico l r)) (h' : ∀ x ∈ Ioo l r, HasDerivAt f (D x) x)
    (E : Finset ℝ) (h'' : ∀ x ∈ Ioo l r, x ∉ E →
      ∃ v, HasDerivAt D v x ∧ 0 ≤ v + f x) :
    (∀ x ∈ Icc l r, f x ≤ 0) ∧ D l ≤ 0 := by
  have hs : ∀ x ∈ Icc l r, 0 < sin x := fun x hx =>
    sin_pos_of_pos_of_lt_pi (hl.trans_le hx.1) (hx.2.trans_lt hu)
  let W := wronskian f D
  have hm : MonotoneOn W (Ico l r) := by
    intro a ha b hb hab
    have hc : ContinuousOn W (Icc a b) := by
      have hD := hd.mono (show Icc a b ⊆ Ico l r from fun _ h =>
        ⟨ha.1.trans h.1,h.2.trans_lt hb.2⟩)
      have hF := hf.mono (Icc_subset_Icc ha.1 hb.2.le)
      exact (hD.mul continuous_sin.continuousOn).sub (hF.mul continuous_cos.continuousOn)
    refine (piecewise E hc ?_).resolve_right (not_lt.mpr hab)
    intro x hx he
    have hx' : x ∈ Ioo l r := ⟨ha.1.trans_lt hx.1,hx.2.trans hb.2⟩
    obtain ⟨v,hv,hv'⟩ := h'' x hx' he
    exact ⟨(v+f x)*sin x,((hv.mul (hasDerivAt_sin x)).sub
      ((h' x hx').mul (hasDerivAt_cos x))).congr_deriv (by ring),
      mul_nonneg hv' (hs x (Ioo_subset_Icc_self hx')).le⟩
  let F := fun x => f x / sin x
  have hF : ContinuousOn F (Icc l r) := hf.div continuous_sin.continuousOn
    fun x hx => (hs x hx).ne'
  have hF' : ∀ x ∈ Ioo l r, HasDerivAt F (W x / sin x^2) x := by
    intro x hx
    exact (h' x hx).div (hasDerivAt_sin x) (hs x (Ioo_subset_Icc_self hx)).ne'
  have hFl : F l = 0 := by simp [F,h₁]
  have hFr : F r ≤ 0 := div_nonpos_of_nonpos_of_nonneg h₂ (hs r ⟨hlr.le,le_rfl⟩).le
  have aux (a b : ℝ) (ha : l ≤ a) (hb : b ≤ r) (hab : a < b) :
      ∃ c ∈ Ioo a b, W c / sin c^2 = (F b - F a)/(b-a) := by
    exact exists_hasDerivAt_eq_slope F (fun c => W c / sin c^2) hab
      (hF.mono (Icc_subset_Icc ha hb))
      (fun x hx => hF' x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)
  constructor
  · intro x hx
    rcases hx.1.eq_or_lt with h|hxl
    · rw [← h,h₁]
    rcases hx.2.eq_or_lt with h|hxr
    · rwa [h]
    by_contra! hx'
    have hp : 0 < F x := div_pos hx' (hs x hx)
    obtain ⟨a,ha,he⟩ := aux l x le_rfl hx.2 hxl
    obtain ⟨b,hb,he'⟩ := aux x r hx.1 le_rfl hxr
    have hpa : 0 < W a / sin a^2 := by
      rw [he,hFl,sub_zero]; exact div_pos hp (sub_pos.mpr hxl)
    have hpb : W b / sin b^2 < 0 := by
      rw [he']; exact div_neg_of_neg_of_pos (sub_neg.mpr (hFr.trans_lt hp)) (sub_pos.mpr hxr)
    have ha' : a ∈ Ico l r := ⟨ha.1.le,ha.2.trans hxr⟩
    have hb' : b ∈ Ico l r := ⟨hx.1.trans hb.1.le,hb.2⟩
    have hwa : 0 < W a := by by_contra! h; exact hpa.not_ge (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
    have hwb : W b < 0 := by by_contra! h; exact hpb.not_ge (div_nonneg h (sq_nonneg _))
    exact (hm ha' hb' (ha.2.trans hb.1).le).not_gt (hwb.trans hwa)
  obtain ⟨x,hx,he⟩ := aux l r le_rfl le_rfl hlr
  have he' : W x / sin x^2 ≤ 0 := by
    rw [he,hFl,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hFr (sub_nonneg.mpr hlr.le)
  have hh : W x ≤ 0 := by by_contra! h; exact he'.not_gt (div_pos h (pow_pos (hs x (Ioo_subset_Icc_self hx)) 2))
  have hl' : W l ≤ 0 := (hm ⟨le_rfl,hlr⟩ ⟨hx.1.le,hx.2⟩ hx.1.le).trans hh
  simp only [W,wronskian,h₁,zero_mul,sub_zero] at hl'
  exact nonpos_of_mul_nonpos_left hl' (hs l ⟨le_rfl,hlr.le⟩)

end Liu.Link.Caps

/-! ## ExteriorComparison — Lemma 10.1 including early coverage of the sphere by a single component -/
namespace Liu.Link.Caps
open Real Set Oler Oler.Local

def model (C U N s : ℝ) := C + (U-C)*cos s/R + (N-C)*(sin s-cos s)
def speed (C U N s : ℝ) := (U-C)*(-sin s)/R + (N-C)*(cos s+sin s)

theorem model_deriv (C U N s : ℝ) : HasDerivAt (model C U N) (speed C U N s) s := by
  exact ((((hasDerivAt_cos s).const_mul (U-C)).div_const R).const_add C).add
    (((hasDerivAt_sin s).sub (hasDerivAt_cos s)).const_mul (N-C)) |>.congr_deriv (by
      unfold speed; ring)

theorem speed_deriv (C U N s : ℝ) :
    HasDerivAt (speed C U N) (C-model C U N s) s := by
  exact ((((hasDerivAt_sin s).neg.const_mul (U-C)).div_const R).add
    (((hasDerivAt_cos s).add (hasDerivAt_sin s)).const_mul (N-C))).congr_deriv (by
      unfold model; ring)

theorem left (C U N : ℝ) : model C U N (π/4) = U ∧
    speed C U N (π/4) = -(U-C) + (N-C)/R := by
  have hc : cos (π/4) = R := cos_pi_div_four
  have hs : sin (π/4) = R := sin_pi_div_four
  unfold model speed
  rw [hc,hs]
  have hp : 0 < R := by linarith [Flux.rRange.1]
  constructor
  · field_simp; ring
  field_simp
  linarith only [congrArg (fun x => (N-C)*x) R_sq]

theorem right (C U N : ℝ) : model C U N (π/2) = N := by
  simp [model]

theorem covered {U s : ℝ} (hu : 2*π*(1-R) ≤ U) (hs : s ∈ Icc (π/4) (π/2)) :
    0 ≤ model (2*π) U 0 s := by
  have hp : 0 < R := by linarith [Flux.rRange.1]
  have hc := cos_nonneg_of_mem_Icc (show s ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [hs.1,pi_pos],hs.2⟩)
  rw [show model (2*π) U 0 s = 2*π*(1-sin s) + (U-2*π*(1-R))*cos s/R by
    unfold model; field_simp; ring]
  exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (sin_le_one _)))
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hu) hc) hp.le)

/-- Uncovered area w, perimeter P and terminal angle β, typically π/2. For C = 2π the comparison can stop at first coverage. -/
structure Exterior (w P : ℝ → ℝ) (C β : ℝ) (E : Finset ℝ) : Prop where
  lo : π/4 < β
  hi : β ≤ π/2
  area : ContinuousOn w (Icc (π/4) β)
  perimeter : ContinuousOn P (Ico (π/4) β)
  first : ∀ s ∈ Ioo (π/4) β, HasDerivAt w (-P s) s
  second : ∀ s ∈ Ioo (π/4) β, s ∉ E → ∃ d, HasDerivAt P d s ∧ d ≤ w s - C
  stop : β = π/2 ∨ (C = 2*π ∧ 2*π*(1-R) ≤ w (π/4) ∧ ∀ s ∈ Icc β (π/2), w s = 0)

variable {w P : ℝ → ℝ} {C β : ℝ} {E : Finset ℝ}

theorem exterior_angle (h : Exterior w P C β E) :
    (∀ s ∈ Icc (π/4) (π/2), w s ≤ model C (w (π/4)) (w (π/2)) s) ∧
    (w (π/4)-C) - (w (π/2)-C)/R ≤ P (π/4) := by
  let U := w (π/4)
  let N := w (π/2)
  let f := fun s => w s - model C U N s
  let D := fun s => -P s - speed C U N s
  have tail (s : ℝ) (hs : s ∈ Icc β (π/2)) : f s ≤ 0 := by
    apply sub_nonpos.mpr
    rcases h.stop with h'|⟨h',hu,hz⟩
    · have he : s = π/2 := le_antisymm hs.2 (h' ▸ hs.1)
      rw [he,right]
    have hn : N = 0 := hz _ ⟨h.hi,le_rfl⟩
    rw [h',hn,hz s hs]
    exact covered hu ⟨h.lo.le.trans hs.1,hs.2⟩
  have hl : f (π/4) = 0 := sub_eq_zero.mpr (left C U N).1.symm
  have hf : ContinuousOn f (Icc (π/4) β) :=
    h.area.sub (continuousOn_of_forall_continuousAt fun x _ => (model_deriv C U N x).continuousAt)
  have hd : ContinuousOn D (Ico (π/4) β) :=
    h.perimeter.neg.sub (continuousOn_of_forall_continuousAt fun x _ => (speed_deriv C U N x).continuousAt)
  have ha : ∀ x ∈ Ioo (π/4) β, HasDerivAt f (D x) x :=
    fun x hx => (h.first x hx).sub (model_deriv C U N x)
  have hb : ∀ x ∈ Ioo (π/4) β, x ∉ E → ∃ v, HasDerivAt D v x ∧ 0 ≤ v+f x := by
    intro x hx he
    obtain ⟨d,hd',hle⟩ := h.second x hx he
    refine ⟨_,hd'.neg.sub (speed_deriv C U N x),?_⟩
    unfold f; linarith
  obtain ⟨hw,hp⟩ := sine_comparison (by positivity) (by linarith [h.hi,pi_pos])
    h.lo hl (tail β ⟨le_rfl,h.hi⟩) hf hd ha E hb
  constructor
  · intro s hs
    exact sub_nonpos.mp (show f s ≤ 0 from (le_total s β).elim
      (fun h' => hw s ⟨hs.1,h'⟩) (fun h' => tail s ⟨h',hs.2⟩))
  unfold D at hp
  rw [(left C U N).2] at hp
  unfold U N at hp
  linarith

theorem lemma101 (h : Exterior w P C β E) :
    (∀ t ∈ Icc 0 R, w (arccos t) ≤
      C + (w (π/4)-C)*t/R + (w (π/2)-C)*(√(1-t^2)-t)) ∧
    (w (π/4)-C) - (w (π/2)-C)/R ≤ P (π/4) := by
  obtain ⟨ha,hp⟩ := exterior_angle h
  refine ⟨?_,hp⟩
  intro t ht
  have ht' : t ≤ 1 := ht.2.trans (by linarith [Flux.rRange.2])
  have hl : π/4 ≤ arccos t := by
    have hh := arccos_le_arccos ht.2
    rwa [show R = cos (π/4) from cos_pi_div_four.symm,
      arccos_cos (by positivity) (by linarith [pi_pos])] at hh
  have hh := ha (arccos t) ⟨hl,arccos_le_pi_div_two.mpr ht.1⟩
  rwa [model,cos_arccos (by linarith [ht.1]) ht',sin_arccos] at hh

end Liu.Link.Caps
