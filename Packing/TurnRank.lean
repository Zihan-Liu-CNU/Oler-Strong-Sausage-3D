module

public import Oler.SolidAngle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology

/-! ## TurnScalar — Moving endpoints of radial cuts and their first variation -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}


def reach (s m t : ℝ) := √(m^2-t^2)/(s*t)
def phase (m k : ℝ) := π/2 - arccos (m*sin (arctan k))
def charge (m t k : ℝ) := phase m k - t * arctan k

theorem reach_sq (_hs : 0 < s) (ht : 0 < t) (hl : t ≤ m) :
    (reach s m t)^2 = (m^2-t^2)/(s*t)^2 := by
  rw [reach,div_pow,sq_sqrt (by nlinarith)]

theorem phase_neg (m k : ℝ) : phase m (-k) = -phase m k := by
  rw [phase,phase,arctan_neg,sin_neg,mul_neg,arccos_neg];ring

theorem phase_reach (hs : 0 < s) (ht : 0 < t) (hl : t < m) (he : s^2 + m^2 = 1) :
    phase m (reach s m t) = arctan (√(m^2-t^2)/s) := by
  have hx : 0 < m^2-t^2 := by nlinarith
  have hm := ht.trans hl
  let z := √(m^2-t^2)/s
  have hz : 0 < z := by unfold z;positivity
  have hk : m^2*(1+z^2) = t^2+z^2 := by
    unfold z
    rw [div_pow,sq_sqrt hx.le];field_simp
    linear_combination (m^2-t^2)*he
  have hw : m*sin (arctan (reach s m t)) = sin (arctan z) := by
    rw [show reach s m t = z / t by unfold reach z;ring]
    clear_value z
    rw [sin_arctan,sin_arctan,← sq_eq_sq₀ (by positivity) (by positivity),
      mul_pow,div_pow,sq_sqrt (by positivity),div_pow z t,div_pow,sq_sqrt (by positivity)]
    field_simp
    linarith only [hk]
  rw [phase,hw,← cos_pi_div_two_sub,arccos_cos (by linarith [arctan_lt_pi_div_two z])
    (by linarith [arctan_pos.mpr hz,pi_pos])]
  unfold z;ring

theorem accel (hs : 0 < s) (he : s^2+m^2=1) (ht : 0 < cos r) (hl : cos r < m)
    (hr : 0 < sin r) :
    HasDerivAt (fun u => arctan (reach s m (cos u)))
      (s/(sin r * √(m^2-cos r^2))) r ∧
    HasDerivAt (fun u => arctan (√(m^2-cos u^2)/s))
      (cos r * (s/(sin r * √(m^2-cos r^2)))) r := by
  have hp : 0 < m^2-cos r^2 := by nlinarith
  have hm := ht.trans hl
  have h0 : HasDerivAt (fun u => m^2-cos u^2) (2*cos r*sin r) r := by
    apply (((hasDerivAt_cos r).pow 2).const_sub (m^2)).congr_deriv;ring
  have hd := h0.sqrt hp.ne'
  have hh := sq_sqrt hp.le
  have hh' : 0 < √(m^2-cos r^2) := by positivity
  have hz := sin_sq_add_cos_sq r
  constructor
  · apply (hd.div ((hasDerivAt_cos r).const_mul s)
      (show s * cos r ≠ 0 by positivity)).arctan.congr_deriv
    simp only [Pi.div_apply]
    field_simp
    rw [hh]
    linear_combination m^2*hz - cos r^2*he
  · apply (hd.div_const s).arctan.congr_deriv
    field_simp
    rw [hh]
    linarith

end Liu.Link.Bend

/-! ## TurnJet — Second-order area comparison with endpoint contribution at least π/2 -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}


def Jet (r : ℝ) (F : ℝ → ℝ) (c : ℝ) :=
  ∃ p d, (∀ᶠ u in 𝓝 r, HasDerivAt F (p u) u) ∧ HasDerivAt p d r ∧ c ≤ d + F r

namespace Jet
variable {F G : ℝ → ℝ} {A B : ℝ}

theorem add (hf : Jet r F A) (hg : Jet r G B) : Jet r (fun u => F u + G u) (A+B) := by
  obtain ⟨p,i,hp,hi,ha⟩ := hf
  obtain ⟨q,j,hq,hj,hb⟩ := hg
  refine ⟨fun u => p u + q u,i+j,?_,hi.add hj,by linarith⟩
  filter_upwards [hp,hq] with u hu hv;exact hu.add hv

theorem sum {α : Type*} (D : Finset α) (F : α → ℝ → ℝ) (c : α → ℝ)
    (hf : ∀ x ∈ D, Jet r (F x) (c x)) :
    Jet r (fun u => ∑ x ∈ D, F x u) (∑ x ∈ D, c x) := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun _ => 0,0,Eventually.of_forall (fun _ => hasDerivAt_const ..),
      hasDerivAt_const ..,by simp⟩
  | @insert a D ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self ..)).add (ih fun _ hx => hf _ (mem_insert_of_mem hx))

theorem eq (hf : Jet r F A) (he : G =ᶠ[𝓝 r] F) : Jet r G A := by
  obtain ⟨p,i,hp,hi,ha⟩ := hf
  refine ⟨p,i,?_,hi,by rw [he.eq_of_nhds];exact ha⟩
  filter_upwards [hp,eventually_eventually_nhds.mpr he] with u hu hv
  exact hu.congr_of_eventuallyEq hv

theorem sub_from (hf : Jet r F A) (he : G =ᶠ[𝓝 r] fun u => B*(1-cos u)-F u) :
    ∃ d, HasDerivAt (deriv G) d r ∧ d + G r ≤ B-A := by
  obtain ⟨p,i,hp,hi,ha⟩ := hf
  have h : deriv G =ᶠ[𝓝 r] fun u => B*sin u - p u := by
    filter_upwards [hp,eventually_eventually_nhds.mpr he] with u hu hv
    have hx := ((((hasDerivAt_cos u).const_sub 1).const_mul B).sub hu).congr_of_eventuallyEq hv
    simpa only [neg_neg] using hx.deriv
  refine ⟨_,(((hasDerivAt_sin r).const_mul B).sub hi).congr_of_eventuallyEq h,?_⟩
  rw [he.eq_of_nhds];linarith
end Jet

theorem fixed (m k r : ℝ) :
    Jet r (fun u => charge m (cos u) k) (phase m k) := by
  refine ⟨fun u => sin u * arctan k,cos r * arctan k,Eventually.of_forall fun u => ?_,
    (hasDerivAt_sin r).mul_const _,by unfold charge;linarith⟩
  simpa only [neg_mul,neg_neg,charge] using
    (((hasDerivAt_cos u).mul_const (arctan k)).const_sub (phase m k))

theorem moving (hs : 0 < s) (he : s^2+m^2=1) (ht : 0 < cos r) (hl : cos r < m)
    (hr : 0 < sin r) :
    Jet r (fun u => charge m (cos u) (reach s m (cos u))) (π/2) := by
  let g := fun u => arctan (reach s m (cos u))
  have H : ∀ᶠ u in 𝓝 r, 0 < cos u ∧ cos u < m ∧ 0 < sin u :=
    (isOpen_lt continuous_const continuous_cos).eventually_mem ht |>.and
      (((isOpen_lt continuous_cos continuous_const).eventually_mem hl).and
        ((isOpen_lt continuous_const continuous_sin).eventually_mem hr))
  have H' : (fun u => charge m (cos u) (reach s m (cos u))) =ᶠ[𝓝 r]
      fun u => arctan (√(m^2-cos u^2)/s) - cos u * g u :=
    H.mono fun u hu => congrArg (fun b => b - cos u*g u) (phase_reach hs hu.1 hu.2.1 he)
  refine Jet.eq (F := fun u => arctan (√(m^2-cos u^2)/s) - cos u * g u)
    ⟨fun u => sin u*g u,_,?_,(hasDerivAt_sin r).mul (accel hs he ht hl hr).1,?_⟩ H'
  · filter_upwards [H] with u hu
    obtain ⟨h₁,h₂⟩ := accel hs he hu.1 hu.2.1 hu.2.2
    apply (h₂.sub ((hasDerivAt_cos u).mul h₁)).congr_deriv
    unfold g;ring
  have hx : 0 < √(m^2-cos r^2) := sqrt_pos.mpr (by nlinarith)
  have hz := arctan_inv_of_pos (div_pos hx hs)
  rw [inv_div] at hz
  rw [show sin r * (s / (sin r * √(m^2-cos r^2))) = s/√(m^2-cos r^2) by field_simp]
  unfold g
  linarith only [hz,arctan_le_self (div_pos hs hx).le]

end Liu.Link.Bend

/-! ## TurnRank — Interior vertices of the dual polyhedron and triple equalities -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}


abbrev Unit (V : Finset Space) := ∀ v ∈ V, ‖v‖ = 1
def Good (V : Finset Space) (z : Space) := ∀ v ∈ V, ⟪z,v⟫ ≤ 1
def face (V : Finset Space) (z : Space) := V.filter fun a => ⟪z,a⟫ = 1
theorem mem_face : a ∈ face V z ↔ a ∈ V ∧ ⟪z,a⟫ = 1 := mem_filter

theorem gap (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hn : a ≠ b) : ⟪a,b⟫ < 1 := by
  have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  rw [norm_sub_sq_real,ha,hb] at h;linarith

theorem pair_dim (ha : ⟪z,a⟫ = 1) (hb : ⟪z,b⟫ = 1) (hn : a ≠ b) :
    finrank ℝ (Submodule.span ℝ ({a,b} : Set Space)) = 2 := by
  have h : LinearIndependent ℝ ![a,b] := by
    apply LinearIndependent.pair_iff.mpr
    intro i j he
    have ht := congrArg (fun v => ⟪z,v⟫) he
    simp only [inner_add_right,real_inner_smul_right,ha,hb,inner_zero_right] at ht
    rw [show j = -i by linarith,neg_smul,← sub_eq_add_neg,← smul_sub] at he
    have hi := (smul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hn)
    exact ⟨hi,by linarith⟩
  have hh := finrank_span_eq_card h
  rw [Matrix.range_cons_cons_empty,Fintype.card_fin] at hh;exact hh

theorem pair_plane (ha : ⟪z,a⟫ = 1) (hb : ⟪z,b⟫ = 1) (hn : a ≠ b)
    (hw : w ≠ 0) (h₁ : ⟪w,a⟫ = 0) (h₂ : ⟪w,b⟫ = 0) :
    Submodule.span ℝ ({a,b} : Set Space) = (ℝ ∙ w)ᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ (rfl|hx)
    · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h₁
    rw [Set.mem_singleton_iff] at hx;subst hx
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h₂
  have h := (ℝ ∙ w).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hw,finrank_euclideanSpace_fin] at h
  rw [pair_dim ha hb hn];omega

theorem rank_three (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : ⟪z,a⟫ = 1) (hb' : ⟪z,b⟫ = 1) (hc' : ⟪z,c⟫ = 1)
    (h₁ : ⟪w,a⟫ = 0) (h₂ : ⟪w,b⟫ = 0) (h₃ : ⟪w,c⟫ = 0) : w = 0 := by
  by_contra hn
  have hm : c ∈ Submodule.span ℝ ({a,b} : Set Space) := by
    rw [pair_plane ha' hb' hab hn h₁ h₂]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h₃
  obtain ⟨i,j,rfl⟩ := Submodule.mem_span_pair.mp hm
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,ha',hb'] at hc'
  have he := real_inner_self_eq_norm_sq (i • a + j • b)
  rw [hc,inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_add_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,ha,hb,
    real_inner_comm a b] at he
  have hz : i*j*(1-⟪a,b⟫) = 0 := by
    have h : (i+j)^2 = 1 := by rw [show i+j = 1 by linarith];norm_num
    linarith only [h,he]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_pos.mpr (gap ha hb hab)).ne') with h|h
  · exact hbc (by simp [h,show j = 1 by linarith])
  exact hac (by simp [h,show i = 1 by linarith])

theorem perp (u v : Space) : ∃ w : Space, w ≠ 0 ∧ ⟪w,u⟫ = 0 ∧ ⟪w,v⟫ = 0 := by
  let S : Finset Space := {u,v}
  let L := Submodule.span ℝ (S:Set Space)
  have h := L.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h
  have ht : finrank ℝ L ≤ 2 := (finrank_span_finset_le_card S).trans card_le_two
  obtain ⟨w,hw,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Lᗮ)
    (fun he => by rw [he,finrank_bot] at h;omega)
  exact ⟨w,hne,(L.mem_orthogonal' w).mp hw _ (Submodule.subset_span (by simp [S])),
    (L.mem_orthogonal' w).mp hw _ (Submodule.subset_span (by simp [S]))⟩

end Liu.Link.Bend
