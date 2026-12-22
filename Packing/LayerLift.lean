module

public import Packing.RimPlanar

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## RimDepth — Uniform error between inscribed ball depth and local coordinates -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}


def depth (D : Set Space) (a : Space) := sSup {r : ℝ | closedBall a r ⊆ D}

theorem inner_bound (hn : ‖n‖ = 1) (hl : ∀ p ∈ D, 0 ≤ height o n p)
    (ha : a ∈ D) (hr : closedBall a s ⊆ D) : s ≤ height o n a := by
  by_cases hs : 0 ≤ s
  · have hh := hl _ (hr (show a-s • n ∈ closedBall a s by
      rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg hs,hn,mul_one]))
    rw [height,sub_right_comm,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn] at hh
    unfold height
    linarith
  exact (le_of_not_ge hs).trans (hl a ha)

theorem depth_bounds (hn : ‖n‖ = 1) (hl : ∀ p ∈ D, 0 ≤ height o n p)
    (ha : a ∈ D) : 0 ≤ depth D a ∧ depth D a ≤ height o n a := by
  have h : (0:ℝ) ∈ {r : ℝ | closedBall a r ⊆ D} := by simp [ha]
  have hu : height o n a ∈ upperBounds {r : ℝ | closedBall a r ⊆ D} :=
    fun _ hr => inner_bound hn hl ha hr
  exact ⟨le_csSup ⟨_,hu⟩ h,csSup_le ⟨_,h⟩ (fun _ hr => hu hr)⟩

theorem depth_lower (h : Sandwich D j A e o n) (he : 0 ≤ e) (ha : a ∈ D)
    (hd : dist a o ≤ 10*A) : height o n a ≤ depth D a + e := by
  obtain ⟨_,hn,_,hl,hi⟩ := h
  have hu : height o n a ∈ upperBounds {r : ℝ | closedBall a r ⊆ D} :=
    fun _ hr => inner_bound hn hl ha hr
  apply sub_le_iff_le_add.mp
  apply le_csSup ⟨_,hu⟩
  intro p hp
  have hb := mem_closedBall.mp hp
  rw [dist_eq_norm] at hb hd
  have hm := real_inner_le_norm (a-o) n
  have hv := real_inner_le_norm (a-p) n
  rw [hn,mul_one] at hm
  rw [hn,mul_one,norm_sub_rev a p,show a-p = (a-o)-(p-o) by abel,inner_sub_left] at hv
  unfold height at hb
  have hh := hi (p-o) (by
    have htri := dist_triangle p a o
    simp only [dist_eq_norm] at htri
    linarith [norm_nonneg (a-o)]) (by linarith)
  rwa [add_sub_cancel] at hh

theorem near_edge (hc : IsClosed D) (ha : a ∈ D) (hn : ‖n‖ = 1)
    (hl : ∀ p ∈ D, 0 ≤ height o n p) (hd : height o n a < 1/2) :
    ∃ b ∈ frontier D, dist a b ≤ 1 := by
  have ho : a-n ∉ interior D := by
    intro hh
    have h := hl _ (interior_subset hh)
    rw [height,sub_right_comm,inner_sub_left,real_inner_self_eq_norm_sq,hn] at h
    unfold height at hd
    linarith
  have hm : a-n ∈ closedBall a 1 := by
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,hn]
  obtain ⟨b,hb,hf⟩ := cross_frontier hc (convex_closedBall a (1:ℝ)).isPreconnected
    (mem_closedBall_self (by norm_num)) hm ha ho
  exact ⟨b,hf,(dist_comm ..).trans_le (mem_closedBall.mp hb)⟩

end Liu.Fold.Rim

/-! ## RimProject — Lifting points in the unit disk of a support plane to the boundary -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}


def proj (f : Space ≃ᵢ Space) (a : Space) := (Euclid.splitSpace (f.symm a)).2
def Frame (f : Space ≃ᵢ Space) (o n : Space) :=
  ∀ a, height o n (f a) = level a

theorem split (hf : Frame f o n) (a b : Space) :
    dist a b ^ 2 = (height o n a - height o n b)^2 + ‖proj f a - proj f b‖^2 := by
  have hh (a) : height o n a = level (f.symm a) := by rw [← hf,f.apply_symm_apply]
  rw [hh,hh,← f.symm.dist_eq a b,dist_eq_norm,← Euclid.split_sq]
  rfl

theorem short (f : Space ≃ᵢ Space) (a b : Space) :
    dist (proj f a) (proj f b) ≤ dist a b := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [← f.symm.dist_eq a b,dist_eq_norm (f.symm a),← Euclid.split_sq,dist_eq_norm]
  exact le_add_of_nonneg_left (sq_nonneg _)

def line (f : Space ≃ᵢ Space) (v : Plane) (t : ℝ) := f (loc (t,v))

theorem line_cont (f : Space ≃ᵢ Space) (v : Plane) : Continuous (line f v) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [line,NNReal.coe_one,one_mul,f.dist_eq,dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp [loc_sq,d2]

theorem lift (hc : IsClosed D) (h : Sandwich D j A s o n) (ha : 1 ≤ A)
    (hs : s ≤ e) (he : 0 ≤ e) (hu : e ≤ 0.0001)
    (hf : Frame f o n) (hd : dist c o ≤ 3*A)
    (hz : 0 ≤ height o n c ∧ height o n c ≤ 1/2+e)
    {v : Plane} (hv : dist v (proj f c) ≤ 1) :
    ∃ u ∈ frontier D, proj f u = v ∧ 0 ≤ height o n u ∧ height o n u ≤ e ∧ dist u c ≤ 2 := by
  have hh (t) : height o n (line f v t) = t := by rw [line,hf,level_loc]
  have hp (t) : proj f (line f v t) = v := by simp [proj,line,loc]
  have hl (t) (ht : t ∈ Set.Icc 0 e) : dist (line f v t) c ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [split hf,hh,hp,← dist_eq_norm]
    have hb : |t-height o n c| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1,hz.2],by linarith [ht.2,hz.1]⟩
    nlinarith [sq_abs (t-height o n c),abs_nonneg (t-height o n c),
      dist_nonneg (x := v) (y := proj f c)]
  have hi : line f v e ∈ D := by
    have hn := (dist_triangle (line f v e) c o).trans (add_le_add (hl e ⟨he,le_rfl⟩) hd)
    have h' := h.2.2.2.2 (line f v e-o) (by rw [← dist_eq_norm]; linarith)
      (hs.trans_eq (hh e).symm)
    rwa [add_sub_cancel] at h'
  have ho := Flat.touch_outside (D := D) ⟨h.2.2.1,h.2.1,h.2.2.2.1⟩ (hh 0)
  obtain ⟨_,⟨t,ht,rfl⟩,hr⟩ := cross_frontier hc
    (isPreconnected_Icc.image (line f v) (line_cont f v).continuousOn)
    (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr he))
    (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr he)) hi ho
  exact ⟨_,hr,hp t,(hh t).symm ▸ ht.1,(hh t).symm ▸ ht.2,hl t ht⟩

end Liu.Fold.Rim

/-! ## RimError — Explicit compression errors and strict comparison -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}


def expand (e : ℝ) := 1+10*e
def stretch (e : ℝ) := 1+410*e

variable {e δ : ℝ}

theorem sq_error (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1)
    (hd : -e ≤ u-v ∧ u-v ≤ e) : -2*e ≤ u^2-v^2 ∧ u^2-v^2 ≤ 2*e := by
  have h : |u^2-v^2| ≤ e*2 := by
    rw [sq_sub_sq,mul_comm (u+v),abs_mul]
    exact mul_le_mul (abs_le.mpr hd) (abs_le.mpr ⟨by linarith [hu.1,hv.1],by linarith [hu.2,hv.2]⟩)
      (abs_nonneg _) ((abs_nonneg _).trans (abs_le.mpr hd))
  rw [mul_comm,abs_le] at h
  exact ⟨by linarith [h.1],h.2⟩

theorem expand_dist (he : 0 ≤ e) (hu : e ≤ 0.0001)
    (h : 1 ≤ u^2+x) (hv : -1/2 ≤ v ∧ v ≤ 1/2) (hd : -e ≤ u-v ∧ u-v ≤ e) :
    0.74 ≤ x ∧ 1 ≤ v^2+(expand e)^2*x := by
  have hb := (sq_error (u := u) (v := v) (e := e)
    ⟨by linarith [hv.1,hd.1],by linarith [hv.2,hd.2]⟩
    ⟨by linarith [hv.1],by linarith [hv.2]⟩ hd).2
  have hx : 0.74 ≤ x := by nlinarith [hv.1,hv.2]
  have hp : 1+20*e ≤ (expand e)^2 := by unfold expand; nlinarith
  exact ⟨hx, by linarith [mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ x),
    mul_le_mul_of_nonneg_left hx he]⟩

theorem tighten (he : 0 < e) (hu : e ≤ 0.0001) (hx : 0.74 ≤ x) (hw : -1/4 ≤ w)
    (hh : expand e*stretch e*y ≤ (expand e)^2*x+w) :
    10*e < x+w-y := by
  have hb : 1 ≤ expand e := by unfold expand; linarith
  have hk : 1 ≤ stretch e := by unfold stretch; linarith
  have hp : 1 ≤ expand e*stretch e := one_le_mul_of_one_le_of_one_le hb hk
  have hq : expand e*stretch e-1 ≤ 421*e := by
    unfold expand stretch
    nlinarith
  have hr : expand e*stretch e ≤ 2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hp)
  have h₁ := mul_le_mul_of_nonneg_left hx he.le
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg he.le (show 0 ≤ x by linarith))
  have h₃ := mul_le_mul_of_nonneg_left hr he.le
  have h₄ : expand e*stretch e*x = (expand e)^2*x+400*(e*x)*expand e := by
    unfold expand stretch; ring
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ expand e*stretch e by linarith)
  linarith only [h₁,h₂,h₃,h₄,hm,hh,he,hq]

end Liu.Fold.Rim

/-! ## RimScaled — Reconstruction of a planar packing using the original depths -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}


def sectionAt (I : Finset Space) (c : Space) := I.filter (fun a => dist a c ≤ 5)
def place (D : Set Space) (f : Space ≃ᵢ Space) (e : ℝ) (a : Space) : Point :=
  (depth D a,expand e • proj f a)
def nearby (D : Set Space) (I : Finset Space) (c : Space) (f : Space ≃ᵢ Space) (e : ℝ) :=
  (sectionAt I c).image (place D f e)

structure Layer (D : Set Space) (I : Finset Space) : Prop where
  pack : UnitSet I
  inside : (I : Set Space) ⊆ D
  range : ∀ a ∈ I, 0 ≤ depth D a ∧ depth D a ≤ 1/2

structure LocalView (D : Set Space) (I : Finset Space) (c : Space)
    (f : Space ≃ᵢ Space) (o n : Space) (e : ℝ) : Prop extends Layer D I where
  center : c ∈ I
  pos : 0 < e
  small : e ≤ 0.0001
  frame : Frame f o n
  close : ∀ a ∈ sectionAt I c, depth D a ≤ height o n a ∧ height o n a ≤ depth D a + e

namespace LocalView
variable (h : LocalView D I c f o n e)
include h

theorem middle : c ∈ sectionAt I c := mem_filter.mpr ⟨h.center,by simp⟩

theorem sep (ha : a ∈ sectionAt I c) (hb : b ∈ sectionAt I c) (hne : a ≠ b) :
    0.74 ≤ ‖proj f a - proj f b‖^2 ∧ 1 ≤ d2 (place D f e a) (place D f e b) := by
  have h₁ := (mem_filter.mp ha).1
  have h₂ := (mem_filter.mp hb).1
  have hs : 1 ≤ ‖a-b‖^2 := h.pack h₁ h₂ hne
  rw [← dist_eq_norm,split h.frame] at hs
  obtain ⟨ha₁,ha₂⟩ := h.range a h₁
  obtain ⟨hb₁,hb₂⟩ := h.range b h₂
  obtain ⟨ha₃,ha₄⟩ := h.close a ha
  obtain ⟨hb₃,hb₄⟩ := h.close b hb
  have hh := expand_dist h.pos.le h.small hs (v := depth D a-depth D b)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  simp only [d2,place,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact hh

theorem valid : Packing (nearby D I c f e) := by
  intro p hp q hq hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
  exact (h.sep ha hb (fun he => hn (congrArg _ he))).2

theorem slab : Slab (nearby D I c f e) := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact h.range _ (mem_filter.mp ha).1

theorem member : place D f e c ∈ nearby D I c f e := mem_image_of_mem _ h.middle

end LocalView

end Liu.Fold.Rim

/-! ## RimStrict — Distance comparison for strict power cells and allocation of surface patches -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}


def score (D : Set Space) (a b : Space) :=
  dist b a ^ 2 - depth D a ^ 2 + weight (depth D a)

def tile (D : Set Space) (I : Finset Space) (c : Space) :=
  frontier D ∩ {b | ∀ a ∈ I, a ≠ c → score D c b < score D a b}

def view (f : Space ≃ᵢ Space) (c : Space) (e : ℝ) (b : Space) :=
  expand e • proj f c + stretch e • (proj f b - proj f c)

theorem weight_range (h : 0 ≤ z ∧ z ≤ 1/2) : 0 ≤ weight z ∧ weight z ≤ 1/4 := by
  obtain ⟨h₁,h₂,_⟩ := d_bounds h.1 h.2
  unfold weight
  exact ⟨mul_nonneg (by linarith) (by linarith),by nlinarith [sq_nonneg (d z-1/2)]⟩

namespace LocalView
variable (h : LocalView D I c f o n e)
include h

theorem vertical (ha : a ∈ sectionAt I c) (hb : 0 ≤ height o n b ∧ height o n b ≤ e) :
    -2*e ≤ (height o n b-height o n a)^2-depth D a^2 ∧
    (height o n b-height o n a)^2-depth D a^2 ≤ 2*e := by
  obtain ⟨ha₁,ha₂⟩ := h.range _ (mem_filter.mp ha).1
  obtain ⟨ha₃,ha₄⟩ := h.close _ ha
  rw [show (height o n b-height o n a)^2 = (height o n a-height o n b)^2 by ring]
  exact sq_error ⟨by linarith [hb.2,h.small],by linarith [hb.1,h.small]⟩
    ⟨by linarith,by linarith⟩ ⟨by linarith [hb.2],by linarith [hb.1]⟩

theorem beats (ha : a ∈ sectionAt I c) (hne : a ≠ c)
    (hb : 0 ≤ height o n b ∧ height o n b ≤ e)
    (hv : power (place D f e c) (view f c e b) ≤ power (place D f e a) (view f c e b)) :
    score D c b < score D a b := by
  have hv' := sub_nonneg.mpr hv
  rw [Oler.Diagram.power_gap] at hv'
  simp only [place,view,add_sub_cancel_left,← smul_sub,real_inner_smul_left,
    real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hv'
  have hw : -1/4 ≤ weight (depth D a) - weight (depth D c) := by
    linarith [(weight_range (h.range a (mem_filter.mp ha).1)).1,
      (weight_range (h.range c h.center)).2]
  have hh := tighten h.pos h.small (h.sep ha h.middle hne).1 hw
    (y := 2*⟪proj f b - proj f c,proj f a - proj f c⟫) (by linarith only [hv'])
  rw [score,score,split h.frame,split h.frame,
    show proj f b - proj f a = (proj f b-proj f c)-(proj f a-proj f c) by abel,
    norm_sub_sq_real (proj f b-proj f c) (proj f a-proj f c)]
  linarith only [hh,(h.vertical ha hb).1,(h.vertical h.middle hb).2,h.pos]

theorem assign (hb : b ∈ frontier D) (hd : dist b c ≤ 2)
    (hz : 0 ≤ height o n b ∧ height o n b ≤ e)
    (hv : view f c e b ∈ powerCell (nearby D I c f e) (place D f e c)) :
    b ∈ tile D I c := by
  refine ⟨hb,?_⟩
  intro a ha hn
  by_cases he : dist a c ≤ 5
  · have hm : a ∈ sectionAt I c := mem_filter.mpr ⟨ha,he⟩
    exact h.beats hm hn hz (hv _ (mem_image_of_mem _ hm))
  have h₁ : 3 < dist b a := by linarith [dist_triangle a b c,dist_comm a b]
  obtain ⟨h₂,h₃⟩ := h.range a ha
  unfold score
  nlinarith [dist_nonneg (x := b) (y := c),sq_nonneg (depth D c),
    (weight_range ⟨h₂,h₃⟩).1,(weight_range (h.range c h.center)).2]

end LocalView

end Liu.Fold.Rim

/-! ## RimOnto — The projected surface patch contains the truncated planar power region -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}


theorem onto (hc : IsClosed D) (h : Sandwich D j A s o n) (ha : 1 ≤ A)
    (hs : s ≤ e) (hd : dist c o ≤ 3*A) (g : LocalView D I c f o n e) :
    zone (nearby D I c f e) (place D f e c) ⊆ view f c e '' tile D I c := by
  intro p hp
  have hk : 1 ≤ stretch e := by unfold stretch; linarith [g.pos]
  have hk' : 0 < stretch e := by linarith
  let q := expand e • proj f c
  let v := proj f c + (stretch e)⁻¹ • (p-q)
  have hv : dist v (proj f c) ≤ 1 := by
    have hh : dist p q ≤ 1 := mem_closedBall.mp hp.1
    rw [dist_eq_norm] at hh
    rw [dist_eq_norm,show v - proj f c = (stretch e)⁻¹ • (p-q) by unfold v; abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hk']
    linarith
  have hz := g.close c g.middle
  obtain ⟨b,hb,he,h₁,h₂,h₃⟩ := lift hc h ha hs g.pos.le g.small g.frame hd
    ⟨(g.range _ g.center).1.trans hz.1,hz.2.trans (add_le_add_left (g.range _ g.center).2 _)⟩ hv
  have he' : view f c e b = p := by
    rw [view,he,show v - proj f c = (stretch e)⁻¹ • (p-q) by unfold v; abel,
      smul_inv_smul₀ hk'.ne']
    unfold q; abel
  refine ⟨b,g.assign hb h₃ ⟨h₁,h₂⟩ ?_,he'⟩
  rw [he']
  exact hp.2

def domain (K : Set Space) (t : ℝ) (I : Finset Space) (c : Space) :=
  (fun x : Space => t • x) ⁻¹' tile (dilate K t) I c ∩ frontier K

theorem map_back (ht : 0 < t) :
    tile (dilate K t) I c ⊆ (fun x : Space => t • x) '' domain K t I c := by
  intro b hb
  let T : Space ≃ₜ Space := Homeomorph.smulOfNeZero t ht.ne'
  have hh : b ∈ frontier (T '' K) := hb.1
  rw [← T.image_frontier] at hh
  obtain ⟨x,hx,rfl⟩ := hh
  exact ⟨x,⟨hb,hx⟩,rfl⟩

theorem view_lip (ht : 0 < t) (he : 0 < e) (c : Space) (f : Space ≃ᵢ Space) :
    LipschitzWith (Real.toNNReal (stretch e*t)) (fun x : Space => view f c e (t • x)) := by
  have hp : 0 < stretch e := by unfold stretch; positivity
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.coe_toNNReal _ (by positivity),view,view,dist_add_left,dist_eq_norm,← smul_sub,
    sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp,← dist_eq_norm,mul_assoc]
  apply mul_le_mul_of_nonneg_left ((short ..).trans _) hp.le
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht,dist_eq_norm]

end Liu.Fold.Rim

/-! ## RimArea — Disjoint measurable patches on the original convex body and scaling of Hausdorff area -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}


theorem measurable (K : Set Space) (t : ℝ) (I : Finset Space) (c : Space) :
    MeasurableSet (domain K t I c) := by
  have ht : MeasurableSet (tile (dilate K t) I c) := by
    let D := dilate K t
    have h : IsOpen (⋂ a ∈ I.erase c, {b | score D c b < score D a b}) := by
      apply isOpen_biInter_finset
      intro a _
      apply isOpen_lt <;> unfold score <;> fun_prop
    have eq : tile D I c = frontier D ∩ ⋂ a ∈ I.erase c, {b | score D c b < score D a b} := by
      ext b
      simp only [tile,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iInter,mem_erase]
      tauto
    rw [show dilate K t = D from rfl,eq]
    exact isClosed_frontier.measurableSet.inter h.measurableSet
  exact (ht.preimage (by fun_prop : Measurable (fun x : Space => t • x))).inter
    isClosed_frontier.measurableSet

def area (K : Set Space) (t : ℝ) (I : Finset Space) (c : Space) :=
  (surfaceMeasure K).real (domain K t I c)*t^2

theorem cover [IsFiniteMeasure (surfaceMeasure K)] (t : ℝ) (I : Finset Space) :
    ∑ c ∈ I, area K t I c ≤ Oler.S K*t^2 := by
  have hd : (I : Set Space).PairwiseDisjoint (domain K t I) := by
    intro a ha b hb hne
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact lt_asymm (hp.1.2 b hb hne.symm) (hq.1.2 a ha hne)
  unfold area
  rw [← sum_mul,← measureReal_biUnion_finset hd (fun _ _ => measurable ..)]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) (sq_nonneg _)

theorem project_bound {Z : Set Plane} {F : Space → Plane} (ht : 0 < t) (he : 0 < e)
    (hp : LipschitzWith (Real.toNNReal (stretch e*t)) F)
    (hi : Z ⊆ F '' domain K t I c) (hf : μH[2] (frontier K) ≠ ⊤) :
    volume.real Z ≤ (stretch e)^2 * area K t I c := by
  have hn := ne_top_of_le_ne_top hf
    (measure_mono (show domain K t I c ⊆ frontier K from Set.inter_subset_right))
  have h := hp.hausdorffMeasure_image_le (d := 2) (by norm_num) (domain K t I c)
  rw [ENNReal.rpow_two] at h
  have hh := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hn)
    ((Transverse.plane_measure Z).trans ((measure_mono hi).trans h))
  have h' : 0 ≤ stretch e*t := by unfold stretch; positivity
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,Real.coe_toNNReal _ h'] at hh
  rw [area,surfaceMeasure,measureReal_ennreal_smul_apply,
    measureReal_restrict_apply (measurable ..),Set.inter_eq_self_of_subset_left
      (show domain K t I c ⊆ frontier K from Set.inter_subset_right),ENNReal.toReal_ofReal (by positivity)]
  rw [measureReal_def,measureReal_def]
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hh
  linarith only [hh]

end Liu.Fold.Rim

/-! ## RimTransfer — Linear error on each patch from the local planar bound -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}


theorem transfer (h : Layer (dilate K t) I) (hc : c ∈ I)
    (ht : 0 < t) (hf : μH[2] (frontier K) ≠ ⊤) (hd : IsClosed (dilate K t))
    (hw : Sandwich (dilate K t) j A s o n) (ha : 1 ≤ A) (hs : 0 ≤ s)
    (he : s < e) (hu : e ≤ 0.0001) (hz : dist c o ≤ 3*A) :
    √3/2 * radius (depth (dilate K t) c)^2 ≤ stretch e ^ 2 * area K t I c := by
  obtain ⟨f,_,hframe⟩ := frame_exists o hw.2.1
  have g : LocalView (dilate K t) I c f o n e := by
    refine ⟨h,hc,hs.trans_lt he,hu,hframe,?_⟩
    intro a hm
    obtain ⟨ha',hh⟩ := mem_filter.mp hm
    exact ⟨(depth_bounds hw.2.1 hw.2.2.2.1 (h.inside ha')).2,
      (depth_lower hw hs (h.inside ha') (by linarith [dist_triangle a c o])).trans
        (add_le_add_right he.le _)⟩
  refine (planar g.valid g.slab g.member).trans (project_bound ht g.pos (view_lip ht g.pos c f) ?_ hf)
  intro p hp
  obtain ⟨b,hb,rfl⟩ := onto hd hw ha he.le hz g hp
  obtain ⟨a,ha',rfl⟩ := map_back ht hb
  exact ⟨a,ha',rfl⟩

theorem buffer (hx : x ≤ 1) (hy : 0 ≤ y) (he : 0 ≤ e)
    (hh : e ≤ 0.0001 → x ≤ stretch e ^ 2 * y) :
    x ≤ y + 10000*e := by
  by_cases h : e ≤ 0.0001
  · rcases le_total 1 y with h' | h'
    · linarith
    have ht : stretch e ^ 2 ≤ 1+10000*e := by unfold stretch; nlinarith
    linarith [hh h,mul_le_mul_of_nonneg_right ht hy,mul_le_mul_of_nonneg_left h' he]
  linarith

theorem radius_bound (hz : 0 ≤ z ∧ z ≤ 1/2) : √3/2 * radius z ^ 2 ≤ 1 := by
  obtain ⟨ha,hb,_⟩ := d_bounds hz.1 hz.2
  change √3/2 * (2*d z-1)^2 ≤ 1
  have h : (2*d z-1)^2 ≤ 1 := by nlinarith
  have hh : √3/2 ≤ 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact (mul_le_mul hh h (sq_nonneg _) zero_le_one).trans (by norm_num)

theorem tile_bound (h : Layer (dilate K t) I) (hc : c ∈ I)
    (ht : 0 < t) (hf : μH[2] (frontier K) ≠ ⊤) (hd : IsClosed (dilate K t))
    (hw : Sandwich (dilate K t) j A s o n) (ha : 1 ≤ A) (hs : 0 ≤ s)
    (he : s < e) (hz : dist c o ≤ 3*A) :
    Polygon.B 6 * radius (depth (dilate K t) c)^2 ≤ 4*(area K t I c + 10000*e) := by
  have hb := buffer (radius_bound (h.range c hc))
    (show 0 ≤ area K t I c from mul_nonneg measureReal_nonneg (sq_nonneg _)) (hs.trans he.le)
    (fun hu => transfer h hc ht hf hd hw ha hs he hu hz)
  rw [Polygon.six]
  linarith only [hb]

end Liu.Fold.Rim

/-! ## LayerCaps — Quantitative six-neighbor criterion from the residual in the circular segment sum -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}


theorem near_six (hy : Packing P) (hs : Slab P) (hp : p ∈ P) {δ : ℝ}
    (hδ : δ ≤ 0.01) (hg : 6 - δ ≤ ∑ q ∈ active P p, ratio p q) :
    (active P p).card = 6 ∧ ∀ q ∈ active P p, len p q ≤ 1+δ := by
  have h (q) (hq : q ∈ active P p) : q ∈ P ∧ 1 ≤ d2 p q ∧ cut p q ≤ rad p := by
    obtain ⟨hq,hc⟩ := mem_filter.mp hq
    obtain ⟨hn,hq⟩ := mem_erase.mp hq
    exact ⟨hq,hy hp hq hn.symm,hc⟩
  have hh (q) (hq : q ∈ active P p) :=
    near_data (hs _ hp) (hs _ (h q hq).1) (h q hq).2.1 (h q hq).2.2
  have he : (∑ q ∈ active P p, ratio p q) =
      ((active P p).card:ℝ) - 12.8 * ∑ q ∈ active P p, slack p q := by
    simp only [ratio,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
  rw [he] at hg
  have hc : (active P p).card ≤ 6 := by
    by_contra hn'
    have hn : 7 ≤ (active P p).card := by omega
    have hb (q) : -π ≤ Angles.az p q ∧ Angles.az p q ≤ π :=
      ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
    have ht := Angles.cyclic (active P p) (Angles.az p) (slack p) 0.95 2 (by omega) hb
      (fun q hq r hr hn g hg he => by
        obtain ⟨ha,hx,h₁⟩ := hh q hq
        obtain ⟨hb,hy',h₂⟩ := hh r hr
        apply secant hg (add_nonneg ha.1 hb.1) (by linarith only [ha.2,hb.2])
        rw [he]
        exact cos_bound (hs _ (h q hq).1) (hs _ (h r hr).1) hx hy' ha.1 hb.1 h₁ h₂
          (separation p (hy (h q hq).1 (h r hr).1 hn)))
    linarith only [ht,hg,hδ,show (7:ℝ) ≤ (active P p).card by exact_mod_cast hn,pi_lt_d2]
  have nn : ∀ q ∈ active P p, 0 ≤ slack p q := fun q hq => (hh q hq).1.1
  have hc' : (active P p).card = 6 := by
    by_contra h'
    have ht : ((active P p).card:ℝ) ≤ 5 := by exact_mod_cast (by omega : (active P p).card ≤ 5)
    linarith [sum_nonneg nn]
  rw [hc'] at hg
  norm_num at hg
  refine ⟨hc',fun q hq => ?_⟩
  obtain ⟨hz,hl,ht⟩ := hh q hq
  have hw : 0 ≤ weight q.1 := by
    obtain ⟨h₁,h₂⟩ := hs _ (h q hq).1
    unfold weight
    obtain ⟨ha,hb,_⟩ := d_bounds h₁ h₂
    exact mul_nonneg (by linarith) (by linarith)
  have he' := single_le_sum nn hq
  have hu : 2*slack p q ≤ δ := by linarith [hz.1]
  nlinarith [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ len p q)]

theorem planar_gap (hy : Packing P) (hs : Slab P) (hp : p ∈ P) :
    √3/2*(radius p.1)^2  + (6-∑ q ∈ active P p, ratio p q)*size p ≤ volume.real (zone P p) := by
  have hh := circle_data (hs _ hp)
  have he := Slicing.closed_disk p.2 ((rad p)^2)
  rw [sqrt_sq hh.1.le,max_eq_left (sq_nonneg _)] at he
  have hsub : zone P p ∪ (⋃ q ∈ active P p, missing p q) ⊆ closedBall p.2 1 :=
    Set.union_subset Set.inter_subset_left (Set.iUnion₂_subset fun _ _ =>
      Set.inter_subset_left.trans (closedBall_subset_closedBall hh.2.1))
  have ht : π*(rad p)^2 ≤ volume.real (zone P p) + (∑ q ∈ active P p, ratio p q)*size p := by
    rw [← he]
    refine (measureReal_mono (disk_cover hy hs hp)
      (measure_ne_top_of_subset hsub measure_closedBall_lt_top.ne)).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl
      ((measureReal_biUnion_finset_le (active P p) (missing p)).trans ?_))
    rw [sum_mul]
    apply sum_le_sum
    intro q hq
    obtain ⟨hq,hc⟩ := mem_filter.mp hq
    obtain ⟨hn,hq⟩ := mem_erase.mp hq
    have hd := hy hp hq hn.symm
    exact (rotate_bound (Oler.Diagram.sep_proj (hs _ hp) (hs _ hq) hd)).trans
      (cap_bound (hs _ hp) (hs _ hq) hd hc)
  have hr : (rad p)^2 = (radius p.1)^2/3 := by
    rw [rad,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [size,hr] at ht ⊢
  linarith only [ht]


end Liu.Fold.Rim

/-! ## LayerStrict — Near-equality area estimate with explicit error -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}



theorem size_lower (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2) : 0.01 ≤ size p := by
  rw [size,rad,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have ha : 0.17 ≤ radius p.1 ^ 2 / 3 := by nlinarith [(radius_bounds hp).1]
  have hb : 0.09 ≤ π/6-√3/4 := by linarith [rt.2,pi_gt_d6]
  nlinarith [mul_le_mul ha hb (by norm_num) (by linarith)]

theorem strict_six (hy : Packing P) (hs : Slab P) (hp : p ∈ P)
    (he : 0 < e) (he' : e ≤ 0.000000001)
    (hu : volume.real (zone P p) ≤ stretch e ^ 2 * (√3/2 * radius p.1 ^ 2 + e)) :
    (active P p).card = 6 ∧ ∀ q ∈ active P p, len p q ≤ 1+2000000*e := by
  apply near_six hy hs hp (by linarith)
  let b := √3/2 * radius p.1 ^ 2
  have hn : 0 ≤ b := by unfold b;positivity
  have ht : b ≤ 1 := radius_bound (hs _ hp)
  have hh : stretch e ^ 2 ≤ 1+1000*e := by unfold stretch;nlinarith
  have hz : volume.real (zone P p) ≤ b + 10000*e := by
    apply hu.trans
    refine (mul_le_mul_of_nonneg_right hh (add_nonneg hn he.le)).trans ?_
    change (1+1000*e)*(b+e) ≤ _
    nlinarith
  unfold b at hz
  linarith only [mul_le_mul_of_nonneg_left (size_lower (hs _ hp))
    (sub_nonneg.mpr (six hy hs hp)),planar_gap hy hs hp,hz,he]

end Liu.Fold.Rim

/-! ## LayerProject — Lifting six planar neighbors to six near contacts in the original configuration -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}



theorem local_six (g : LocalView D I c f o n e)
    (he : e ≤ 0.000000001)
    (hsmall : ∀ a ∈ sectionAt I c, depth D a ≤ e)
    (h : volume.real (zone (nearby D I c f e) (place D f e c)) ≤
        stretch e ^ 2 * (√3/2 * radius (depth D c) ^ 2 + e)) :
    ∃ T : Finset Space, T ⊆ I ∧ T.card = 6 ∧ ∀ a ∈ T, a ≠ c ∧ dist a c ≤ 1+3000000*e := by
  obtain ⟨hc,hg⟩ := strict_six g.valid g.slab g.member g.pos he h
  let T := I.filter fun a => a ≠ c ∧ dist a c ≤ 1+3000000*e
  have ht : active (nearby D I c f e) (place D f e c) ⊆ T.image (place D f e) := by
    intro q hq
    obtain ⟨hn,hm⟩ := mem_erase.mp (mem_filter.mp hq).1
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨(mem_filter.mp ha).1,
      fun h => hn (congrArg _ h),?_⟩,rfl⟩
    have he' := g.pos
    have hl := hg _ hq
    simp only [len,place,← smul_sub,norm_smul,Real.norm_eq_abs,expand,
      abs_of_pos (by linarith : 0 < 1+10*e)] at hl
    have hh : ‖proj f a - proj f c‖ ≤ 1+2000000*e := by
      nlinarith [norm_nonneg (proj f a - proj f c)]
    have hh' (a) (ha : a ∈ sectionAt I c) : 0 ≤ height o n a ∧ height o n a ≤ 2*e :=
      ⟨(g.range _ (mem_filter.mp ha).1).1.trans (g.close _ ha).1,by
        linarith [(g.close _ ha).2,hsmall _ ha]⟩
    apply le_of_sq_le_sq _ (by positivity)
    rw [split g.frame]
    have hh₁ : (height o n a - height o n c)^2 ≤ (2*e)^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ 2*e)]
      exact abs_le.mpr ⟨by linarith [hh' _ ha,hh' _ g.middle],by linarith [hh' _ ha,hh' _ g.middle]⟩
    nlinarith [norm_nonneg (proj f a - proj f c)]
  obtain ⟨S,hs,hc'⟩ := exists_subset_card_eq
    (hc.ge.trans ((card_le_card ht).trans card_image_le))
  exact ⟨S,hs.trans (filter_subset ..),hc',fun a ha => (mem_filter.mp (hs ha)).2⟩

end Liu.Fold.Rim

/-! ## LayerLift — Recovering six neighboring centers at the surface of the convex body -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Edge Oler.Circular
variable {D K : Set Space} {s t A e L C : ℝ} {a b c n o : Space} {j : Grid}
  {f : Space ≃ᵢ Space} {I : Finset Space}


theorem six_lift (h : Layer (dilate K t) I) (hc : c ∈ I)
    (ht : 0 < t) (hf : μH[2] (frontier K) ≠ ⊤) (hd : IsClosed (dilate K t))
    (hw : Sandwich (dilate K t) j A s o n) (ha : 1 ≤ A) (hs : 0 ≤ s)
    (he : s < e) (hu : e ≤ 0.000000001) (hz : dist c o ≤ 3*A) 
    (hsmall : ∀ a ∈ sectionAt I c, depth (dilate K t) a ≤ e)
    (harea : area K t I c ≤ √3/2 * radius (depth (dilate K t) c)^2 + e) :
    ∃ T : Finset Space, T ⊆ I ∧ T.card = 6 ∧ ∀ a ∈ T, a ≠ c ∧ dist a c ≤ 1+3000000*e := by
  obtain ⟨f,_,hframe⟩ := frame_exists o hw.2.1
  have g : LocalView (dilate K t) I c f o n e := by
    refine ⟨h,hc,hs.trans_lt he,by linarith,hframe,?_⟩
    intro a hm
    obtain ⟨ha',hh⟩ := mem_filter.mp hm
    exact ⟨(depth_bounds hw.2.1 hw.2.2.2.1 (h.inside ha')).2,
      (depth_lower hw hs (h.inside ha') (by linarith [dist_triangle a c o])).trans
        (add_le_add_right he.le _)⟩
  refine local_six g hu hsmall (le_trans ?_ (mul_le_mul_of_nonneg_left harea (sq_nonneg _)))
  refine project_bound ht g.pos (view_lip ht g.pos c f) ?_ hf
  intro p hp
  obtain ⟨b,hb,rfl⟩ := onto hd hw ha he.le hz g hp
  obtain ⟨a,ha',rfl⟩ := map_back ht hb
  exact ⟨a,ha',rfl⟩


end Liu.Fold.Rim
