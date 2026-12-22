module

public import Packing.Conclusion
public import Oler.Bridge
public import Oler.Cutoff
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Oler.Frame
public import Oler.Shallow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Oler.PowerComplete
public import Oler.Attained

/-!
## OlerLink — Meshes, finite balance and unit-separated sets

Complete.lean instantiates the upstream results using Full.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace Pointwise
namespace Liu.Link
open Oler Oler.Local MeasureTheory Finset Real Metric

theorem normalization :
    B.rho = Oler.rho ∧ B.R = Oler.R ∧ B.b = Oler.b ∧ B.tau = Oler.tau := by
  refine ⟨rfl,rfl,rfl,?_⟩
  have hs : rho*R^3 = 1/2 := by
    calc
      _ = (rho*R)*R^2 := by ring
      _ = 1/2 := by rw [R_sq]; unfold R; linarith [rho_sq]
  change (2*π/3-(1+12*b))/(4*π*R^2) = (rho*R^3/3-(1+12*b)/(4*π))/R^2
  rw [hs,R_sq]
  field_simp
  ring

variable {X : Finset Space} {k : ℕ}

/-- Equation (2.3) by evaluating the signed measure on the whole space. -/
theorem scalar (m : Mesh X k) :
    B.rho * volume.real (covered X) = (X.card : ℝ) +
      B.b * (∑ p ∈ X, kappa X p) + ∑ c, m.gamma c := by
  have h := m.sum_P MeasurableSet.univ
  rw [sums, count_total, loss_eval, Set.univ_inter] at h
  simp only [Mesh.P_total, sum_neg_distrib,atom_total,mul_one,← mul_sum] at h
  rw [normalization.1,normalization.2.2.1]
  linarith

/-- Equation (2.2) retains the bounds for noncritical cells and critical edge clusters. -/
theorem local_signs (m : Mesh X k) (law : m.Laws) :
    (∀ c, m.crit c = ∅ → 0 ≤ m.gamma c) ∧ (∀ E ∈ m.edges, 0 ≤ m.cluster E) := by
  refine ⟨?_,law.edges⟩
  intro c hc
  have h := law.cells c
  rw [hc,ite_eq_right Finset.not_nonempty_empty] at h
  exact (mul_nonneg (by linarith [Oler.tau_lower] : 0 ≤ tau)
    (m.exposed.nonneg c MeasurableSet.univ)).trans h

/-- One loss measure satisfies (2.4) and (2.5). Each signed term has zero total mass. -/
theorem marked (m : Mesh X k) (law : m.Laws) :
    (∀ c, m.nuCell c Set.univ = 0) ∧ (∀ E, m.nuEdge E Set.univ = 0) ∧
    ∀ F : Set Space, MeasurableSet F → volume F ≠ ⊤ →
      count X F - B.rho*volume.real F + (m.Delta law).real F =
        (∑ c, m.nuCell c F) + ∑ E ∈ m.edges, m.nuEdge E F ∧
      (∑ p ∈ X, B.b*kappa X p*atom p F) + B.rho*volume.real (F \ covered X) +
        B.tau*(surface X).real F ≤ (m.Delta law).real F := by
  refine ⟨m.cell_zero,m.edge_zero,?_⟩
  intro F hf hb
  rw [normalization.2.2.2]
  exact ⟨m.balance law hf hb,m.dominates law hf hb⟩

/-- The total lower bound from finite balance retains the contact deficit. -/
theorem accounting (m : Mesh X k) (law : m.Laws) :
    (X.card:ℝ) + b*(∑ p ∈ X, kappa X p) + tau*(surface X).real Set.univ ≤
    rho*volume.real (covered X) := by
  have h := m.inside_lower law MeasurableSet.univ
  rw [m.inside_eval MeasurableSet.univ,m.total_zero,count_total,Set.univ_inter,loss_eval] at h
  simp only [atom_total,mul_one,← mul_sum] at h
  linarith

/-- Insert a contact along u in a supporting half-space. The weighted kissing bound gives a deficit of at least one at p. -/
theorem supporting_deficit (hw : WeightedKissing) (hx : UnitSet X)
    {p u : Space} (hp : p ∈ X) (hu : ‖u‖ = 1)
    (hs : ∀ q ∈ X, ⟪u,q-p⟫ ≤ 1/2) : 1 ≤ kappa X p := by
  let z := p+u
  have hz (q : Space) (hq : q ∈ X) : 1 ≤ ‖z-q‖^2 := by
    change 1 ≤ ‖p+u-q‖^2
    rw [show p+u-q = u-(q-p) by abel, norm_sub_sq_real,hu]
    by_cases e : q = p
    · subst q; simp
    · linarith [hs q hq, hx hq hp e]
  have hout : z ∉ X := fun h => by have hh := hz z h; norm_num at hh
  have neq : z ≠ p := fun h => hout (h.symm ▸ hp)
  have hi : UnitSet (insert z X) := by
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
    · exact (ne rfl).elim
    · exact hz _ hb
    · rw [norm_sub_rev]; exact hz _ ha
    · exact hx ha hb ne
  have h := hw _ hi p (mem_insert_of_mem hp)
  have one : value p z = 1 := by
    rw [value,norm_sub_rev,show z-p = u by unfold z; abel,hu]
    norm_num [kiss]
  rw [kappa, erase_insert_of_ne neq, sum_insert (fun h => hout (mem_of_mem_erase h)),one] at h
  unfold kappa
  linarith

/-- Deep-site hemisphere inclusion in Section 11.2 from convex projection and the finite weighted contact bound. -/
theorem deep_ball (hw : WeightedKissing) (hx : UnitSet X) {p : Space}
    (hp : p ∈ X) (hd : kappa X p < 1) :
    closedBall p (1/2) ⊆ convexHull ℝ (X : Set Space) := by
  let K := convexHull ℝ (X : Set Space)
  have cp : IsCompact K := X.finite_toSet.isCompact_convexHull ℝ
  have cv : Convex ℝ K := convex_convexHull _ _
  have sub : (X : Set Space) ⊆ K := subset_convexHull ℝ _
  intro x hxball
  change x ∈ K
  by_contra hmiss
  obtain ⟨y,hy,he⟩ := exists_norm_eq_iInf_of_complete_convex
    (show K.Nonempty from ⟨p,sub hp⟩) cp.isComplete cv x
  have supp := (norm_eq_iInf_iff_real_inner_le_zero cv hy).mp he
  have hn : 0 < ‖x-y‖ := norm_sub_pos_iff.mpr (fun e => hmiss (e.symm ▸ hy))
  let u := ‖x-y‖⁻¹ • (x-y)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
  apply hd.not_ge
  refine supporting_deficit hw hx hp hu ?_
  intro q hq
  have hleft : ⟪u,q-y⟫ ≤ 0 := by
    unfold u
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (supp q (sub hq))
  have hright : ⟪u,x-p⟫ ≤ 1/2 := by
    have hb := Metric.mem_closedBall.mp hxball
    rw [dist_eq_norm] at hb
    exact (real_inner_le_norm _ _).trans (by rw [hu,one_mul]; exact hb)
  have hmid : 0 ≤ ⟪u,x-y⟫ := by
    unfold u
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    positivity
  rw [show q-p = (q-y)-(x-y)+(x-p) by abel,inner_add_right,inner_sub_right]
  linarith

def parallel (X : Finset Space) (r : ℝ) : Set Space :=
  convexHull ℝ (X : Set Space) + closedBall 0 r

theorem parallel_compact (X : Finset Space) (r : ℝ) : IsCompact (parallel X r) :=
  (X.finite_toSet.isCompact_convexHull ℝ).add (isCompact_closedBall _ _)

theorem covered_sub {r : ℝ} (hr : R ≤ r) : covered X ⊆ parallel X r := by
  intro x hx
  obtain ⟨p,hp,hxp⟩ := Set.mem_iUnion₂.mp hx
  refine Set.mem_add.mpr ⟨p,subset_convexHull ℝ (X : Set Space) hp,x-p,?_,by abel⟩
  rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
  exact (mem_closedBall.mp hxp).trans hr

/-- For nonempty configurations and r ≥ R, bound the Lebesgue volume directly without Steiner coefficients or numerical tables. -/
theorem large_radius (hw : WeightedKissing) (hx : UnitSet X) (hne : X.Nonempty)
    (m : Mesh X k) (law : m.Laws) {r : ℝ} (hr : R ≤ r) :
    (X.card:ℝ)/√2 < volume.real (parallel X r) := by
  let u : Space := !₂[(1:ℝ),0,0]
  have hu : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    norm_num [u,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  obtain ⟨p,hp,hmax⟩ := X.exists_max_image (fun q => ⟪u,q⟫) hne
  have deficit := supporting_deficit hw hx hp hu (fun q hq => by
    rw [inner_sub_right]
    linarith [hmax q hq])
  have ht := deficit.trans (Finset.single_le_sum law.kissing hp)
  have hc := accounting m law
  have hpos : 0 < b*(∑ q ∈ X, kappa X q) :=
    mul_pos (by linarith [b_bounds.1]) (by linarith)
  have ha : 0 ≤ tau*(surface X).real Set.univ :=
    mul_nonneg (by linarith [tau_lower]) measureReal_nonneg
  have hv : volume.real (covered X) ≤ volume.real (parallel X r) :=
    measureReal_mono (covered_sub hr) (parallel_compact X r).measure_lt_top.ne
  have hd : 0 < rho := by linarith [rho_bounds.1]
  change (X.card:ℝ)/rho < _
  rw [div_lt_iff₀ hd,mul_comm]
  linarith [mul_le_mul_of_nonneg_left hv hd.le]

end Liu.Link
end
end

/-! ## Sites -/
@[expose] public section
noncomputable section
open scoped Classical Pointwise
set_option autoImplicit false
namespace Liu.Link
open Oler Oler.Local MeasureTheory Finset Real Metric

variable {X : Finset Space}

def site (X : Finset Space) (i : Fin X.card) : Space := (X.equivFin.symm i).val

theorem site_mem (i : Fin X.card) : site X i ∈ X := (X.equivFin.symm i).property

def contact (p q : Space) : ℝ := if p = q then 1 else value p q

def weights (X : Finset Space) (i j : Fin X.card) := contact (site X i) (site X j)

theorem weights_diag (i : Fin X.card) : weights X i i = 1 := by simp [weights,contact]

theorem weights_le (hx : UnitSet X) (i j : Fin X.card) : weights X i j ≤ 1 := by
  unfold weights contact
  split
  · exact le_rfl
  next h =>
    apply Oler.kiss_le_one
    rw [← sq_le_sq₀ zero_le_one (norm_nonneg _),one_pow]
    exact hx (site_mem i) (site_mem j) h

end Liu.Link
end
end

/-!
## Common — Lemma 12.1 on common contact weights

Rational bounds on transverse radii and real Taylor estimates give an upper bound of 6.5 by
pointwise summation.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link
open Oler Oler.Local Finset Real

namespace Lens

theorem axis (p q : Space) :
    ∃ f : Space → Point, (∀ u v, d2 (f u) (f v) = ‖u-v‖^2) ∧
    f p = (-(‖p-q‖/2),0) ∧ f q = (‖p-q‖/2,0) := by
  let L := Euclid.splitSpace.symm (-(‖p-q‖/2),0)
  let H := Euclid.splitSpace.symm (‖p-q‖/2,0)
  have he : ‖q-p‖ = ‖H-L‖ := by
    rw [norm_sub_rev,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← Euclid.split_sq H L]
    simp only [H,L,Equiv.apply_symm_apply,d2,sub_self,norm_zero]
    ring
  let g := (ℝ ∙ ((q-p)-(H-L)))ᗮ.reflection
  have hg : g (q-p) = H-L := Submodule.reflection_sub he
  refine ⟨fun u => Euclid.splitSpace (g (u-p)+L),?_,?_,?_⟩
  · intro u v
    rw [Euclid.split_sq,add_sub_add_right_eq_sub,← map_sub,sub_sub_sub_cancel_right,g.norm_map]
  · simp [L]
  · simp [hg,H]

theorem bounds {d c : ℝ} {p : Point} (hd : 1 ≤ d) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hl : 1 ≤ d2 (-(d/2),0) p ∧ d2 (-(d/2),0) p ≤ 1+c)
    (hr : 1 ≤ d2 (d/2,0) p ∧ d2 (d/2,0) p ≤ 1+c) :
    -c/2 ≤ p.1 ∧ p.1 ≤ c/2 ∧ 1 - d^2/4 ≤ ‖p.2‖^2 ∧ ‖p.2‖^2 ≤ 1+c-d^2/4 := by
  simp only [d2,zero_sub,norm_neg] at hl hr
  have hcd := mul_nonneg (sub_nonneg.mpr hd) hc
  have hd' : 0 < d := by linarith
  have lo : -c/2 ≤ p.1 := by
    apply (mul_le_mul_iff_right₀ hd').mp
    linarith
  have hi : p.1 ≤ c/2 := by
    apply (mul_le_mul_iff_right₀ hd').mp
    linarith
  refine ⟨lo,hi,?_,?_⟩
  · rcases le_total 0 p.1 with hp | hp
    · linarith [mul_nonneg hp (show 0 ≤ d-p.1 by linarith)]
    · linarith [mul_nonneg (neg_nonneg.mpr hp) (show 0 ≤ d+p.1 by linarith)]
  · linarith [sq_nonneg p.1]

def z (p : Point) : ℂ := ⟨p.2 0,p.2 1⟩

theorem length_z (p : Point) : ‖z p‖ = ‖p.2‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.normSq_apply]
  simp [z,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  ring

theorem polar (p q : Point) :
    d2 p q = (p.1-q.1)^2 + ‖p.2‖^2 + ‖q.2‖^2 -
      2 * cos ((z p).arg - (z q).arg) * ‖p.2‖ * ‖q.2‖ := by
  have dot : cos ((z p).arg - (z q).arg) * ‖p.2‖ * ‖q.2‖ =
      p.2 0*q.2 0+p.2 1*q.2 1 := by
    rw [← length_z,← length_z,cos_sub]
    calc
      _ = (‖z p‖*cos (z p).arg)*(‖z q‖*cos (z q).arg) +
        (‖z p‖*sin (z p).arg)*(‖z q‖*sin (z q).arg) := by ring
      _ = _ := by simp only [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg,z]
  rw [Angles.coord]
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs] at *
  linarith

structure Row (c A G b t : ℝ) (k : ℕ) : Prop where
  c0 : 0 ≤ c
  c1 : c ≤ 1
  a0 : 0 ≤ A
  api : A ≤ π
  gap : 2*π < ((k:ℝ)+1)*A
  k1 : 1 ≤ k
  cosA : G ≤ cos A
  g0 : 0 ≤ G
  b0 : 0 ≤ b
  t0 : 0 ≤ t
  bt : t*b ≤ 1
  cap : b^2*(0.75+c) ≤ 0.75
  low : c^2+c+max 0 (2-2*G*t)*0.75 < 1
  high : c^2+(1+b^2-2*G*b)*(0.75+c) < 1
  high0 : 0 ≤ 1+b^2-2*G*b
  diag : c^2+2*(1-G)*(0.75+c) < 1

variable {c A G b t : ℝ} {k : ℕ}

theorem ordered (h : Row c A G b t k) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hx : x^2 ≤ 0.75+c) (hd : x^2-y^2 ≤ c) :
    c^2+x^2+y^2-2*G*x*y < 1 := by
  have x0 := hy.trans hyx
  rcases le_total y (b*x) with hby | hby
  · have hv : y^2 ≤ 0.75 := calc
      _ ≤ (b*x)^2 := pow_le_pow_left₀ hy hby _
      _ = b^2*x^2 := mul_pow _ _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hx (sq_nonneg b)).trans h.cap
    have ht : t*y ≤ x := calc
      _ ≤ t*(b*x) := mul_le_mul_of_nonneg_left hby h.t0
      _ = t*b*x := (mul_assoc ..).symm
      _ ≤ x := mul_le_of_le_one_left x0 h.bt
    have hp := mul_le_mul_of_nonneg_left ht (mul_nonneg h.g0 hy)
    have hv' := mul_le_mul (le_max_right 0 (2-2*G*t)) hv (sq_nonneg y) (le_max_left ..)
    linarith only [h.low,hp,hv',hd]
  rcases le_total (y+b*x) (2*G*x) with hs | hs
  · have hp := mul_nonneg (sub_nonneg.mpr hby) (sub_nonneg.mpr hs)
    have hq := mul_le_mul_of_nonneg_left hx h.high0
    linarith only [hp,hq,h.high]
  · have hp := mul_nonneg (sub_nonneg.mpr hyx)
      (show 0 ≤ x+y-2*G*x by linarith)
    have hq := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (h.cosA.trans (cos_le_one _)))
    linarith only [hp,hq,h.diag]


theorem small (h : Row c A G b t k) {d : ℝ} (hd : 1 ≤ d) {p q : Point}
    (hpl : 1 ≤ d2 (-(d/2),0) p ∧ d2 (-(d/2),0) p ≤ 1+c)
    (hpr : 1 ≤ d2 (d/2,0) p ∧ d2 (d/2,0) p ≤ 1+c)
    (hql : 1 ≤ d2 (-(d/2),0) q ∧ d2 (-(d/2),0) q ≤ 1+c)
    (hqr : 1 ≤ d2 (d/2,0) q ∧ d2 (d/2,0) q ≤ 1+c)
    (hcos : G ≤ cos ((z p).arg - (z q).arg)) : d2 p q < 1 := by
  obtain ⟨lp,rp,up,vp⟩ := bounds hd h.c0 h.c1 hpl hpr
  obtain ⟨lq,rq,uq,vq⟩ := bounds hd h.c0 h.c1 hql hqr
  have ha : (p.1 - q.1)^2 ≤ c^2 := by
    linarith [mul_nonneg (show 0 ≤ c-(p.1-q.1) by linarith)
      (show 0 ≤ c+(p.1-q.1) by linarith)]
  have hs := pow_le_pow_left₀ zero_le_one hd 2
  have hc := mul_le_mul_of_nonneg_right hcos (mul_nonneg (norm_nonneg p.2) (norm_nonneg q.2))
  rw [polar]
  rcases le_total ‖q.2‖ ‖p.2‖ with hle | hle
  · have h' := ordered h (norm_nonneg _) hle (by linarith) (by linarith)
    linarith only [ha,hc,h']
  · have h' := ordered h (norm_nonneg _) hle (by linarith) (by linarith)
    linarith only [ha,hc,h']

variable {X : Finset Space}

theorem distinct {i j : Fin X.card} (h : i ≠ j) : site X i ≠ site X j :=
  fun e => h (X.equivFin.symm.injective (Subtype.ext e))

def neighbors (i j : Fin X.card) (l : ℝ) :=
  ((univ.erase i).erase j).filter (fun v =>
    max ‖site X i - site X v‖ ‖site X j - site X v‖ ≤ l)

theorem count {l : ℝ} (h : Row (l^2-1) A G b t k) (hx : UnitSet X)
    {i j : Fin X.card} (hij : i ≠ j) : (neighbors i j l).card ≤ k := by
  let p := site X i
  let q := site X j
  obtain ⟨f,iso,hl,hr⟩ := axis p q
  have hd : 1 ≤ ‖p-q‖ := by
    rw [← sq_le_sq₀ zero_le_one (norm_nonneg _),one_pow]
    exact hx (site_mem i) (site_mem j) (distinct hij)
  let s := neighbors i j l
  let y := fun v => f (site X v)
  have ends : ∀ v ∈ s, (1 ≤ d2 (-(‖p-q‖/2),0) (y v) ∧
        d2 (-(‖p-q‖/2),0) (y v) ≤ 1+(l^2-1)) ∧
      (1 ≤ d2 (‖p-q‖/2,0) (y v) ∧ d2 (‖p-q‖/2,0) (y v) ≤ 1+(l^2-1)) := by
    intro v hv
    obtain ⟨hmem,hv'⟩ := mem_filter.mp hv
    obtain ⟨hj,hi'⟩ := mem_erase.mp hmem
    have hi := (mem_erase.mp hi').1
    obtain ⟨hu,hv⟩ := max_le_iff.mp hv'
    unfold y
    rw [← hl,← hr,iso,iso,add_sub_cancel]
    exact ⟨⟨hx (site_mem i) (site_mem v) (distinct hi.symm),
      pow_le_pow_left₀ (norm_nonneg _) hu 2⟩,⟨hx (site_mem j) (site_mem v) (distinct hj.symm),
      pow_le_pow_left₀ (norm_nonneg _) hv 2⟩⟩
  by_contra! hk
  have hcard : k + 1 ≤ s.card := hk
  have h2 : 2 ≤ s.card := by have := h.k1; omega
  let θ := fun v => (z (y v)).arg
  have ht : ∀ v, -π ≤ θ v ∧ θ v ≤ π :=
    fun _ => ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  have hu : s.card*A ≤ 2*π := by
    simpa only [zero_mul,sub_zero] using Angles.cyclic s θ (fun _ => 0) A 0 h2 ht (by
      intro u hu v hv huv g hg he
      rw [zero_mul,sub_zero]
      by_contra! ha
      have hcos : G ≤ cos (θ u - θ v) := by
        rw [← he]
        exact h.cosA.trans (cos_le_cos_of_nonneg_of_le_pi hg h.api ha.le)
      have hlo : 1 ≤ d2 (y u) (y v) := by
        unfold y
        rw [iso]
        exact hx (site_mem u) (site_mem v) (distinct huv)
      exact hlo.not_gt (small h hd (ends u hu).1 (ends u hu).2
        (ends v hv).1 (ends v hv).2 hcos))
  have hcast : (k:ℝ)+1 ≤ (s.card:ℝ) := by exact_mod_cast hcard
  exact h.gap.not_ge ((mul_le_mul_of_nonneg_right hcast h.a0).trans hu)

set_option maxHeartbeats 600000 in
theorem row5 : Row (1.065^2-1) 1.0472 0.4999 0.9209 1.0858 5 := by
  constructor <;> norm_num [max_def]
  · linarith [pi_gt_three]
  · linarith [pi_lt_d6]
  · refine le_of_lt (lt_trans ?_ (sum_lt_cos (by norm_num) (n := 6) ⟨3,rfl⟩ (by decide)))
    norm_num [Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 600000 in
theorem row6 : Row (1.13^2-1) 0.8976 0.6234 0.8546 1.1701 6 := by
  constructor <;> norm_num [max_def]
  · linarith [pi_gt_three]
  · linarith [pi_lt_d6]
  · refine le_of_lt (lt_trans ?_ (sum_lt_cos (by norm_num) (n := 6) ⟨3,rfl⟩ (by decide)))
    norm_num [Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 600000 in
theorem row7 : Row (1.195^2-1) 0.7854 0.7071 0.7979 1.2532 7 := by
  constructor <;> norm_num [max_def]
  · linarith [pi_gt_three]
  · linarith [pi_lt_d6]
  · refine le_of_lt (lt_trans ?_ (sum_lt_cos (by norm_num) (n := 6) ⟨3,rfl⟩ (by decide)))
    norm_num [Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 600000 in
theorem row8 : Row (1.26^2-1) 0.6982 0.766 0.7488 1.3354 8 := by
  constructor <;> norm_num [max_def]
  · linarith [pi_gt_three]
  · linarith [pi_lt_d6]
  · refine le_of_lt (lt_trans ?_ (sum_lt_cos (by norm_num) (n := 6) ⟨3,rfl⟩ (by decide)))
    norm_num [Finset.sum_range_succ,Nat.factorial]

def step (d l : ℝ) : ℝ := if d ≤ l then 1 else 0

theorem four {d : ℝ} (hd : 1 ≤ d) :
    4*kiss d ≤ step d 1.065 + step d 1.13 + step d 1.195 + step d 1.26 := by
  unfold step kiss
  by_cases h1 : d ≤ 1.065
  · rw [ite_eq_left h1,ite_eq_left (by linarith),ite_eq_left (by linarith),ite_eq_left (by linarith)]
    rcases max_choice (0:ℝ) ((63/50-d)/(13/50)) with h | h <;> rw [h] <;> linarith
  rw [ite_eq_right h1]
  by_cases h2 : d ≤ 1.13
  · rw [ite_eq_left h2,ite_eq_left (by linarith),ite_eq_left (by linarith)]
    rcases max_choice (0:ℝ) ((63/50-d)/(13/50)) with h | h <;> rw [h] <;> linarith
  rw [ite_eq_right h2]
  by_cases h3 : d ≤ 1.195
  · rw [ite_eq_left h3,ite_eq_left (by linarith)]
    rcases max_choice (0:ℝ) ((63/50-d)/(13/50)) with h | h <;> rw [h] <;> linarith
  rw [ite_eq_right h3]
  split <;> rcases max_choice (0:ℝ) ((63/50-d)/(13/50)) with h | h <;> rw [h] <;> linarith

theorem step_sum {i j : Fin X.card} {l : ℝ} (h : Row (l^2-1) A G b t k)
    (hx : UnitSet X) (hij : i ≠ j) :
    ∑ v ∈ (univ.erase i).erase j, step
      (max ‖site X i-site X v‖ ‖site X j-site X v‖) l ≤ (k:ℝ) := by
  have hcast : ((neighbors i j l).card:ℝ) ≤ k := by exact_mod_cast count h hx hij
  convert hcast using 1
  unfold step neighbors
  rw [← sum_filter]
  simp

theorem smaller (x y : ℝ) : min (kiss x) (kiss y) ≤ kiss (max x y) := by
  rcases max_choice x y with h | h
  · rw [h]; exact min_le_left ..
  · rw [h]; exact min_le_right ..

end Lens

open Lens in
/-- Equation (12.5) for any two distinct sites in a unit-separated configuration in three dimensions. -/
theorem common_weight {X : Finset Space} (hx : UnitSet X) {i j : Fin X.card} (hij : i ≠ j) :
    ∑ v ∈ (univ.erase i).erase j, min (weights X i v) (weights X j v) ≤ 6.5 := by
  let d := fun v => max ‖site X i-site X v‖ ‖site X j-site X v‖
  have hlocal : ∀ v ∈ (univ.erase i).erase j,
      4*min (weights X i v) (weights X j v) ≤
        step (d v) 1.065 + step (d v) 1.13 + step (d v) 1.195 + step (d v) 1.26 := by
    intro v hv
    obtain ⟨hvj,hvi⟩ := mem_erase.mp hv
    have hi := distinct (mem_erase.mp hvi).1.symm
    have hj := distinct hvj.symm
    have hd : 1 ≤ d v := by
      refine le_trans ?_ (le_max_left ..)
      rw [← sq_le_sq₀ zero_le_one (norm_nonneg _),one_pow]
      exact hx (site_mem i) (site_mem v) hi
    simp only [weights,contact,ite_eq_right hi,ite_eq_right hj,value]
    exact le_trans (mul_le_mul_of_nonneg_left (smaller _ _) (by norm_num)) (four hd)
  have ht := sum_le_sum hlocal
  simp only [← mul_sum,sum_add_distrib,d] at ht
  linarith only [ht,step_sum row5 hx hij,step_sum row6 hx hij,
    step_sum row7 hx hij,step_sum row8 hx hij]

end Liu.Link
end
end

/-!
## Geometric — From the upstream power diagram to both conclusions

The parameters hw and hs have the upstream types. Complete.lean supplies both proofs from Full.
-/
@[expose] public section
noncomputable section
open scoped Classical Pointwise
set_option autoImplicit false
namespace Liu.Link
open Oler Oler.Local MeasureTheory Finset Real Metric

variable {X : Finset Space}

abbrev actual (X : Finset Space) (hx : UnitSet X) := Power.geometricMeshes.m X hx

theorem certified (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hx : UnitSet X) : (actual X hx).Certificate :=
  ⟨hw,Marchal.hminus,Marchal.bounds.1.le,hs,Power.geometricMeshes.cells X hx,
    Power.geometricMeshes.edges X hx⟩

theorem mesh_laws (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hx : UnitSet X) : (actual X hx).Laws :=
  (certified hw hs hx).laws hx

theorem parallel_lower (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hx : UnitSet X) (hne : X.Nonempty) {r : ℝ} (hr : R ≤ r) :
    (X.card:ℝ)/√2 < volume.real (parallel X r) :=
  large_radius hw hx hne (actual X hx) (mesh_laws hw hs hx) hr

/-- Large-scale folding estimate for Theorem A, uniform over all admissible bodies. -/
def WindowEstimates (r s : ℝ) : Prop :=
  ∃ t₀ c₁ c₂ c₃ : ℝ, ∀ K, Body K → Roundness r s K →
    ∀ t : ℝ, 1 ≤ t → t₀ ≤ t → ∀ X, Fits K t X →
      ∃ B T F Z gap : ℝ, 0 ≤ B ∧ 0 ≤ T ∧
        2*((X.card:ℝ)-√2*(V K*t^3)) = F-T+Z+gap ∧
        Z-0.96*T ≤ 2/√3*(S K*t^2)-0.04*B+c₁*t ∧
        |F| ≤ 0.02*(B+T)+c₂*t ∧ gap ≤ c₃*t

theorem linear_max {r s : ℝ} (h : WindowEstimates r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K, Body K → Roundness r s K → ∀ t : ℝ, 1 ≤ t →
      (NK K t:ℝ) ≤ √2*V K*t^3 + S K/√3*t^2 + C*t := by
  obtain ⟨t₀,c₁,c₂,c₃,hw⟩ := h
  let C := max 0 ((c₁+c₂+c₃)/2)
  have hlarge : ∀ K, Body K → Roundness r s K → ∀ t : ℝ, 1 ≤ t → t₀ ≤ t →
      ∀ X, Fits K t X → Oler.excess K t X ≤ S K/√3*t^2+C*id t := by
    intro K hk hround t ht ht₀ X hx
    obtain ⟨B,T,F,Z,gap,hb,hl,he,ha,hf,hg⟩ := hw K hk hround t ht ht₀ X hx
    have hi := A.oler_bound hb hl he ha hf hg
    have hc := mul_le_mul_of_nonneg_right (le_max_right 0 ((c₁+c₂+c₃)/2))
      (show 0 ≤ t by linarith)
    rw [show 1/√3*S K = S K/√3 by ring] at hi
    unfold Oler.excess Oler.rho C
    rw [id_eq]
    linarith
  obtain ⟨D,hd,hD⟩ := Oler.extend_rate (f := id) (C := C)
    (le_max_left _ _) (fun _ ht => ht) Body hlarge
  exact ⟨D,hd,fun K hk hr => (Oler.upper_iff_max hk D id).mp (hD K hk hr)⟩

/-! ## Weights, deep sites and neighbors determined by a finite set -/

theorem deficit_eq (i : Fin X.card) : B.deficit (weights X) i = kappa X (site X i) := by
  let p := site X i
  have h : (∑ j, weights X i j) = ∑ q ∈ X, contact p q :=
    (Fintype.sum_equiv X.equivFin.symm (weights X i)
      (fun q : ↥X => contact p q.val) (fun _ => rfl)).trans (sum_coe_sort X (contact p))
  have he : (∑ q ∈ X.erase p, contact p q) = ∑ q ∈ X.erase p, value p q :=
    sum_congr rfl (fun q hq => ite_eq_right (mem_erase.mp hq).1.symm)
  have hp : p ∈ X := site_mem i
  have hs := Finset.sum_erase_eq_sub (f := contact p) hp
  rw [he,show contact p p = 1 by simp [contact]] at hs
  unfold B.deficit
  rw [h]
  change _ = 12 - ∑ q ∈ X.erase p, value p q
  linarith

def deep (X : Finset Space) : Finset (Fin X.card) :=
  univ.filter fun i => kappa X (site X i) < 1

def near (X : Finset Space) : Finset (Fin X.card) :=
  univ.filter fun i => i ∉ deep X ∧ ∃ j ∈ deep X, dist (site X i) (site X j) < 2*R

def DeepBalls (X : Finset Space) : Prop :=
  ∀ i ∈ deep X, closedBall (site X i) (1/2) ⊆ convexHull ℝ (X : Set Space)

theorem deep_balls (hw : WeightedKissing) (hx : UnitSet X) : DeepBalls X :=
  fun i hi => deep_ball hw hx (site_mem i) (mem_filter.mp hi).2

/-- The remaining estimates use the actual mesh. The field cells compares uncovered volume with local contributions. -/
structure NewEstimates (X : Finset Space) (hx : UnitSet X) (a : ℝ) where
  Q : Fin X.card → ℝ
  area : Fin X.card → ℝ
  area_nonneg : ∀ i ∈ deep X, 0 ≤ area i
  cells : (actual X hx).Laws →
    (∑ i, Q i) + rho*(volume.real (covered X)-volume.real (parallel X a)) ≤
       b*(∑ p ∈ X, kappa X p) + ∑ c, (actual X hx).gamma c
  ordinary : ∀ i ∉ deep X, 0 ≤ Q i
  close : ∀ i ∈ near X, B.p X.card ≤ Q i
  inside : DeepBalls X → ∀ i ∈ deep X,
    b*kappa X (site X i) - B.excess a + tau*area i ≤ Q i
  admissible : DeepBalls X → (deep X).Nonempty →
    rho*volume.real (parallel X a) < (X.card:ℝ) →
    (B.w (deep X).card+0.904)^3 ≤ (X.card:ℝ)
  far : DeepBalls X → (deep X).Nonempty →
    rho*volume.real (parallel X a) < (X.card:ℝ) →
    0 < B.diameterBound X.card (B.w (deep X).card) →
    ∀ i ∉ deep X, B.pay X.card (B.w (deep X).card) ≤ Q i
  surface : (deep X).Nonempty →
    1.2*(B.s (deep X).card)^2 ≤ ((near X).card : ℝ)+(∑ i ∈ deep X, area i)/π

def assemble (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hx : UnitSet X) {a : ℝ} (d : NewEstimates X hx a) :
    B.LocalData X.card a (volume.real (parallel X a)) where
  D := deep X
  Y := near X
  Q := d.Q
  area := d.area
  f := weights X
  diag := weights_diag
  weight_le := weights_le hx
  kissing i := by rw [deficit_eq]; exact hw X hx _ (site_mem i)
  deep i hi := by rw [deficit_eq]; exact (mem_filter.mp hi).2
  separate := disjoint_left.mpr (fun _ h => (mem_filter.mp h).2.1)
  area_nonneg := d.area_nonneg
  balance := by
    have h := scalar (actual X hx)
    rw [normalization.1,normalization.2.2.1] at h
    change (∑ i, d.Q i) ≤ rho*volume.real (parallel X a)-(X.card:ℝ)
    linarith only [h,d.cells (mesh_laws hw hs hx)]
  ordinary := d.ordinary
  near := d.close
  inside i hi := by
    rw [deficit_eq,normalization.2.2.2]
    exact d.inside (deep_balls hw hx) i hi
  admissible := d.admissible (deep_balls hw hx)
  far := d.far (deep_balls hw hx)
  surface := d.surface
  common _ _ _ _ hij := common_weight hx hij

/-- Require the Steiner formula for parallel volume without an extra convention for the surface area of lower-dimensional hulls. -/
def Steiner (X : Finset Space) : Prop :=
  ∃ V S M : ℝ, 0 ≤ V ∧ 0 ≤ S ∧ 0 ≤ M ∧
    ∀ r : ℝ, 0 < r → volume.real (parallel X r) = B.W V S M r

theorem all_positive (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hx : UnitSet X) (hne : X.Nonempty) (hSteiner : Steiner X)
    (hnew : ∀ a, B.Threshold X.card a → Nonempty (NewEstimates X hx a))
    {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
    (X.card:ℝ)/√2 < volume.real (parallel X r) := by
  obtain ⟨v,s,m,hv,hs',hm,he⟩ := hSteiner
  obtain ⟨a,ha,_⟩ := B.threshold_unique (card_pos.mpr hne)
  obtain ⟨d⟩ := hnew a ha
  have h := B.at_threshold ha (assemble hw hs hx d)
  rw [he a ha.1] at h
  rw [he r hr]
  exact B.all_radii hv hs' hm ha h r hr

end Liu.Link
end
end
