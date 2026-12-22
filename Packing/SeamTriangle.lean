module

public import Packing.ArcIsoperimetry
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace Topology

/-! ## Jump — Local jumps modulo two up to null sets and locally constant terms -/
namespace Liu.Link.Seam
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

abbrev Bit := ZMod 2
abbrev Ink := Space → Bit
def bit (P : Prop) : Bit := if P then 1 else 0

theorem two (x : Bit) : x+x = 0 := by revert x;decide
theorem cases_bit (x : Bit) : x = 0 ∨ x = 1 := by revert x;decide

def near (x : Space) := 𝓝 x ⊓ ae (volume : Measure Space)

instance (x : Space) : NeBot (near x) := by
  apply inf_neBot_iff.mpr
  intro A ha B hb
  obtain ⟨V,hv,ho,hx⟩ := _root_.mem_nhds_iff.mp ha
  by_contra hh
  have hs : V ⊆ Bᶜ := fun z hz hz' => hh ⟨z,hv hz,hz'⟩
  exact (ho.measure_pos volume ⟨x,hx⟩).ne' (measure_mono_null hs (mem_ae_iff.mp hb))

def stable (x : Space) : AddSubgroup Ink where
  carrier := {f | ∃ v, ∀ᶠ y in near x, f y = v}
  add_mem' := by
    rintro f g ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w,(hv.and hw).mono fun y h => congrArg₂ (· + ·) h.1 h.2⟩
  zero_mem' := ⟨0,Eventually.of_forall fun _ => rfl⟩
  neg_mem' := by
    rintro f ⟨v,hv⟩
    exact ⟨-v,hv.mono fun _ h => congrArg Neg.neg h⟩

abbrev Q (x : Space) := Ink ⧸ stable x
def jump (x : Space) : Ink →+ Q x := QuotientAddGroup.mk' (stable x)

theorem pair_zero (q : Q x) : q+q = 0 := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  rw [← map_add,show f+f = 0 from funext fun _ => two _,map_zero]

theorem vanish {f : Ink} : jump x f = 0 ↔ ∃ v, ∀ᶠ y in near x, f y = v :=
  QuotientAddGroup.eq_zero_iff _

theorem equal {f g : Ink} (h : ∃ v, ∀ᶠ y in near x, f y + g y = v) :
    jump x f = jump x g := by
  have he := (vanish (x := x) (f := f+g)).mpr h
  rw [map_add] at he
  exact add_right_cancel (he.trans (pair_zero _).symm)

def side (f : Ink) (v : Bit) : Set Space := {x | ∀ᶠ y in near x, f y = v}

theorem side_open (f : Ink) (v : Bit) : IsOpen (side f v) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨A,hA,B,hB,he⟩ := mem_inf_iff.mp (show {y | f y = v} ∈ near x from hx)
  filter_upwards [eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 x, y ∈ A from hA)] with z hz
  exact mem_inf_iff.mpr ⟨A,hz,B,hB,he⟩

theorem side_unique {f : Ink} {v t : Bit} (h : x ∈ side f v) (h' : x ∈ side f t) : v = t := by
  obtain ⟨_,h,h'⟩ := ((show ∀ᶠ y in near x, f y = v from h).and h').exists
  exact h.symm.trans h'

def patch (f : Ink) (v : Bit) := ball (0:Space) 1 ∩ side f v

theorem patch_open (f : Ink) (v : Bit) : IsOpen (patch f v) :=
  isOpen_ball.inter (side_open ..)

theorem frontier_jump {f : Ink} {v : Bit} (h : x ∈ frontier (patch f v))
    (hx : x ∈ ball (0:Space) 1) : jump x f ≠ 0 := by
  intro he
  obtain ⟨w,hw⟩ := vanish.mp he
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp h.1 (side f w) ((side_open ..).mem_nhds hw)
  have hh := side_unique hy hy'.2
  exact h.2 ((patch_open ..).interior_eq.symm ▸ (show x ∈ patch f v from ⟨hx,hh ▸ hw⟩))

def Regular (f : Ink) := ∀ᵐ x ∂volume, x ∈ side f (f x)

theorem reg_add {f g : Ink} (hf : Regular f) (hg : Regular g) : Regular (f+g) := by
  filter_upwards [hf,hg] with x hx hy
  exact ((show ∀ᶠ y in near x, f y = f x from hx).and hy).mono fun _ h => congrArg₂ (·+·) h.1 h.2

theorem reg_sum {ι : Type} (I : Finset ι) (f : ι → Ink)
    (h : ∀ i ∈ I, Regular (f i)) : Regular (∑ i ∈ I, f i) :=
  sum_induction f Regular (fun _ _ => reg_add) (ae_of_all _ fun x => (show ∀ᶠ y in near x, (0 : Ink) y = 0 from Eventually.of_forall fun _ => rfl)) h

end Liu.Link.Seam

/-! ## SeamPlane — Independence of the jump from the chosen normal to a plane through two rays -/
namespace Liu.Link.Seam
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

abbrev Form := Space →ₗ[ℝ] ℝ

theorem exists_plane (s : Finset Space) (hs : s.card ≤ 2) :
    ∃ l : Form, l ≠ 0 ∧ ∀ a ∈ s, l a = 0 := by
  have h : Submodule.span ℝ (s : Set Space) < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro he
    have h' : finrank ℝ (Submodule.span ℝ (s : Set Space)) ≤ s.card := finrank_span_finset_le_card s
    rw [he,finrank_top,show finrank ℝ Space = 3 from finrank_euclideanSpace_fin] at h'
    omega
  obtain ⟨f,hf,hh⟩ := Submodule.exists_le_ker_of_lt_top _ h
  exact ⟨f,hf,fun _ h => hh (Submodule.subset_span h)⟩

def plane (s : Finset Space) : Form :=
  if h : s.card ≤ 2 then (exists_plane s h).choose else 0

def wall (a b : Space) := plane {a,b}

theorem wall_data (a b : Space) : wall a b ≠ 0 ∧ wall a b a = 0 ∧ wall a b b = 0 := by
  have hc : ({a,b} : Finset Space).card ≤ 2 := card_le_two
  rw [wall,plane,dite_eq_left hc]
  obtain ⟨h,hh⟩ := (exists_plane {a,b} hc).choose_spec
  exact ⟨h,hh a (by simp),hh b (by simp)⟩

theorem off {l : Form} (h : l ≠ 0) : ∀ᵐ x ∂volume, l x ≠ 0 := by
  rw [ae_iff]
  exact measure_mono_null (fun _ hx => not_not.mp hx)
    (Measure.addHaar_submodule volume l.ker (mt LinearMap.ker_eq_top.mp h))

def Mem (a b x : Space) := ∃ i j : ℝ, 0 < i ∧ 0 < j ∧ x = i • a + j • b

def edge (x a b : Space) : Q x :=
  if Mem a b x then jump x (fun y => bit (0 < wall a b y)) else 0

theorem edge_symm (x a b : Space) : edge x a b = edge x b a := by
  have he (a b : Space) : Mem a b x → Mem b a x := by
    rintro ⟨i,j,hi,hj,h⟩
    exact ⟨j,i,hj,hi,h.trans (add_comm ..)⟩
  simp only [edge,show Mem a b x ↔ Mem b a x from ⟨he a b,he b a⟩,wall,Finset.pair_comm b a]

theorem edge_arc (h : edge x a b ≠ 0) (hx : x ≠ 0) : direction x ∈ Graph.arc a b := by
  obtain ⟨i,j,hi,hj,he⟩ : Mem a b x := by
    by_contra hn
    exact h (ite_eq_right hn)
  exact ArcTube.arc_combo hi.le hj.le (norm_pos_iff.mpr hx) one_pos (by rw [one_smul,← he])

theorem side_change (l : Form) (h : l ≠ 0) {k : ℝ} (hk : k ≠ 0)
    (hl : ∀ y, wall a b y = l y*k) :
    jump x (fun y => bit (0 < l y)) = jump x (fun y => bit (0 < wall a b y)) := by
  apply equal
  rcases hk.lt_or_gt with h'|h'
  · refine ⟨1,?_⟩
    filter_upwards [(off h).filter_mono (show near x ≤ ae volume from inf_le_right)] with y hy
    simp only [hl]
    rcases hy.lt_or_gt with hh|hh
    · simp [bit,hh.not_gt,mul_pos_of_neg_of_neg hh h']
    simp [bit,hh,(mul_neg_of_pos_of_neg hh h').not_gt]
  refine ⟨0,Eventually.of_forall fun y => ?_⟩
  simp only [hl,mul_pos_iff_of_pos_right h',two]

def Free (a b c : Space) :=
  ∀ i j k : ℝ, i • a + j • b + k • c = 0 → i = 0 ∧ j = 0 ∧ k = 0

def combine (a b c : Space) : (ℝ × ℝ × ℝ) →ₗ[ℝ] Space where
  toFun t := t.1 • a + t.2.1 • b + t.2.2 • c
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul];abel
  map_smul' := by intros; simp [smul_add,mul_smul]

def coords (h : Free a b c) : Space ≃ₗ[ℝ] (ℝ × ℝ × ℝ) :=
  (LinearEquiv.ofInjectiveOfFinrankEq (combine a b c) (by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    rintro ⟨i,j,k⟩ he
    obtain ⟨rfl,rfl,rfl⟩ := h i j k he
    exact Submodule.zero_mem _) (by
    rw [finrank_prod,finrank_prod,finrank_self,show finrank ℝ Space = 3 from finrank_euclideanSpace_fin])).symm

structure Chart (a b c : Space) (l m n : Form) : Prop where
  left : l a = 1 ∧ l b = 0 ∧ l c = 0
  mid : m a = 0 ∧ m b = 1 ∧ m c = 0
  last : n a = 0 ∧ n b = 0 ∧ n c = 1
  eq : ∀ x, x = l x • a + m x • b + n x • c

theorem chart (h : Free a b c) : ∃ l m n, Chart a b c l m n := by
  let d := coords h
  let l := (LinearMap.fst ℝ ℝ (ℝ × ℝ)).comp d.toLinearMap
  let m := ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).comp d.toLinearMap
  let n := ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).comp d.toLinearMap
  have h₁ : d a = (1,0,0) := d.symm.injective (by rw [d.symm_apply_apply];change a = (1:ℝ) • a + (0:ℝ) • b + (0:ℝ) • c;simp)
  have h₂ : d b = (0,1,0) := d.symm.injective (by rw [d.symm_apply_apply];change b = (0:ℝ) • a + (1:ℝ) • b + (0:ℝ) • c;simp)
  have h₃ : d c = (0,0,1) := d.symm.injective (by rw [d.symm_apply_apply];change c = (0:ℝ) • a + (0:ℝ) • b + (1:ℝ) • c;simp)
  exact ⟨l,m,n,by constructor <;> first | exact fun x => (d.symm_apply_apply x).symm | simp [l,m,n,h₁,h₂,h₃]⟩

end Liu.Link.Seam

/-! ## SeamTriangle — The jump of a triangular cone as the sum of the three arc jumps -/
namespace Liu.Link.Seam
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

def paint (a b c : Space) : Ink := fun x =>
  bit (∃ i j k : ℝ, 0 < i ∧ 0 < j ∧ 0 < k ∧ x = i • a + j • b + k • c)

def End (a x : Space) := ∃ t : ℝ, 0 < t ∧ x = t • a

variable {l m n : Form}
namespace Chart
variable (D : Chart a b c l m n)
include D

theorem cycle : Chart b c a m n l := by
  refine ⟨⟨D.mid.2.1,D.mid.2.2,D.mid.1⟩,⟨D.last.2.1,D.last.2.2,D.last.1⟩,
    ⟨D.left.2.1,D.left.2.2,D.left.1⟩,fun x => (D.eq x).trans (by abel)⟩

theorem test (x : Space) : paint a b c x = bit (0 < l x ∧ 0 < m x ∧ 0 < n x) := by
  unfold paint
  congr 1
  apply propext
  constructor
  · rintro ⟨i,j,k,hi,hj,hk,rfl⟩
    simp [map_smul,D.left.1,D.left.2.1,D.left.2.2,D.mid.1,D.mid.2.1,D.mid.2.2,
      D.last.1,D.last.2.1,D.last.2.2,hi,hj,hk]
  exact fun h => ⟨_,_,_,h.1,h.2.1,h.2.2,D.eq x⟩

theorem pos_iff : Mem b c x ↔ l x = 0 ∧ 0 < m x ∧ 0 < n x := by
  constructor
  · rintro ⟨i,j,hi,hj,rfl⟩
    simp [map_smul,D.left.2.1,D.left.2.2,D.mid.2.1,D.mid.2.2,D.last.2.1,D.last.2.2,hi,hj]
  refine fun h => ⟨_,_,h.2.1,h.2.2,?_⟩
  simpa only [h.1,zero_smul,zero_add] using D.eq x

theorem along (hm : Mem b c x) : jump x (paint a b c) = edge x b c := by
  have hh := D.pos_iff.mp hm
  have hw := wall_data b c
  have hy (y : Space) : wall b c y = l y * wall b c a := by
    conv_lhs => rw [D.eq y,map_add,map_add,map_smul,map_smul,map_smul,hw.2.1,hw.2.2]
    simp
  have hp : wall b c a ≠ 0 := fun h => hw.1 (LinearMap.ext fun y => (hy y).trans (by rw [h,mul_zero];rfl))
  have hl : l ≠ 0 := fun h => by have hh := D.left.1; simp [h] at hh
  rw [edge,ite_eq_left hm,← side_change l hl hp hy]
  apply equal
  refine ⟨0,Eventually.filter_mono (show near x ≤ 𝓝 x from inf_le_left) ?_⟩
  filter_upwards [m.continuous_of_finiteDimensional.continuousAt.eventually (lt_mem_nhds hh.2.1),
    n.continuous_of_finiteDimensional.continuousAt.eventually (lt_mem_nhds hh.2.2)] with y h h'
  simp only [D.test y,show 0 < m y from h,show 0 < n y from h',and_true,two]

theorem inside_jump (hx : l x ≠ 0) (hy : m x ≠ 0) (hz : n x ≠ 0) :
    x ∈ side (paint a b c) (paint a b c x) := by
  have hh (f : Form) (h : f x ≠ 0) : ∀ᶠ y in 𝓝 x, 0 < f y ↔ 0 < f x := by
    rcases h.lt_or_gt with h|h
    · filter_upwards [f.continuous_of_finiteDimensional.continuousAt.eventually
        (gt_mem_nhds h)] with y hy
      simp only [h.not_gt,(show f y < 0 from hy).not_gt]
    filter_upwards [f.continuous_of_finiteDimensional.continuousAt.eventually
      (lt_mem_nhds h)] with y hy
    exact iff_of_true hy h
  apply Eventually.filter_mono (show near x ≤ 𝓝 x from inf_le_left)
  filter_upwards [hh _ hx,hh _ hy,hh _ hz] with y ha hb hc
  rw [D.test,D.test,ha,hb,hc]

theorem outer (hx : l x < 0) : jump x (paint a b c) = 0 := by
  apply vanish.mpr
  refine ⟨0,Eventually.filter_mono (show near x ≤ 𝓝 x from inf_le_left) ?_⟩
  filter_upwards [l.continuous_of_finiteDimensional.continuousAt.eventually
    (gt_mem_nhds hx)] with y hy
  simp [D.test,bit,(show l y < 0 from hy).not_gt]

theorem clear (hx : x ≠ 0) (ha : ¬ End a x) (hb : ¬ End b x) (hc : ¬ End c x)
    (h₁ : ¬ Mem a b x) (h₂ : ¬ Mem b c x) (h₃ : ¬ Mem c a x) :
    jump x (paint a b c) = 0 := by
  have hcycle (a b c : Space) : paint a b c = paint b c a := by
    funext x
    unfold paint
    congr 1
    apply propext
    constructor
    · rintro ⟨i,j,k,h,g,f,rfl⟩; exact ⟨_,_,_,g,f,h,by abel⟩
    rintro ⟨i,j,k,h,g,f,rfl⟩; exact ⟨_,_,_,f,h,g,by abel⟩
  rcases lt_or_ge (l x) 0 with h|h
  · exact D.outer h
  rcases lt_or_ge (m x) 0 with g|g
  · rw [hcycle];exact D.cycle.outer g
  rcases lt_or_ge (n x) 0 with f|f
  · rw [hcycle,hcycle b];exact D.cycle.cycle.outer f
  have ht := D.eq x
  rcases h.eq_or_lt with h|h <;> rcases g.eq_or_lt with g|g <;> rcases f.eq_or_lt with f|f
  · exact (hx (by simpa [← h,← g,← f] using ht)).elim
  · exact (hc ⟨_,f,by simpa [← h,← g] using ht⟩).elim
  · exact (hb ⟨_,g,by simpa [← h,← f] using ht⟩).elim
  · exact (h₂ (D.pos_iff.mpr ⟨h.symm,g,f⟩)).elim
  · exact (ha ⟨_,h,by simpa [← g,← f] using ht⟩).elim
  · exact (h₃ (D.cycle.pos_iff.mpr ⟨g.symm,f,h⟩)).elim
  · exact (h₁ (D.cycle.cycle.pos_iff.mpr ⟨f.symm,h,g⟩)).elim
  exact vanish.mpr ⟨_,D.inside_jump h.ne' g.ne' f.ne'⟩

end Chart

theorem regular_paint (h : Free a b c) : Regular (paint a b c) := by
  obtain ⟨l,m,n,D⟩ := chart h
  have aux {l : Form} {a : Space} (h : l a = 1) : l ≠ 0 := fun hh => by simp [hh] at h
  filter_upwards [off (aux D.left.1),off (aux D.mid.2.1),off (aux D.last.2.2)] with x ha hb hc
  exact D.inside_jump ha hb hc

theorem paint_jump (h : Free a b c) (hx : x ≠ 0)
    (ha : ¬ End a x) (hb : ¬ End b x) (hc : ¬ End c x) :
    jump x (paint a b c) = edge x a b + edge x b c + edge x c a := by
  obtain ⟨l,m,n,D⟩ := chart h
  have hc' (a b c : Space) : paint a b c = paint b c a := by
    funext x
    unfold paint
    congr 1
    apply propext
    constructor
    · rintro ⟨i,j,k,h,g,f,rfl⟩; exact ⟨_,_,_,g,f,h,by abel⟩
    rintro ⟨i,j,k,h,g,f,rfl⟩; exact ⟨_,_,_,f,h,g,by abel⟩
  have he {a b} (h : ¬ Mem a b x) : edge x a b = 0 := ite_eq_right h
  by_cases h₁ : Mem a b x
  · have h' := D.cycle.cycle.pos_iff.mp h₁
    rw [hc',hc' b,D.cycle.cycle.along h₁,he (mt D.pos_iff.mp fun h => h'.2.1.ne' h.1),
      he (mt D.cycle.pos_iff.mp fun h => h'.2.2.ne' h.1),add_zero,add_zero]
  by_cases h₂ : Mem b c x
  · have h' := D.pos_iff.mp h₂
    rw [D.along h₂,he h₁,he (mt D.cycle.pos_iff.mp fun h => h'.2.1.ne' h.1),zero_add,add_zero]
  by_cases h₃ : Mem c a x
  · rw [hc',D.cycle.along h₃,he h₁,he h₂,zero_add,zero_add]
  rw [D.clear hx ha hb hc h₁ h₂ h₃,he h₁,he h₂,he h₃,add_zero,add_zero]

end Liu.Link.Seam
