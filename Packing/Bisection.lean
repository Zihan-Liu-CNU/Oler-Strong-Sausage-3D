module

public import Packing.Endpoint

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise Topology

/-! ## Boxes — Brunn–Minkowski in three dimensions by subdivision into boxes -/
namespace Liu.Link.BM
open Oler MeasureTheory Real Metric Finset Filter

@[ext] structure Box where
  lo : Fin 3 → ℝ
  hi : Fin 3 → ℝ
  ordered : lo ≤ hi

namespace Box
variable (P Q : Box) (j : Fin 3) {A : Set Space}

def rect : Set Space := WithLp.ofLp ⁻¹' Set.Icc P.lo P.hi
def side (j : Fin 3) := P.hi j - P.lo j
def span := ∑ k, P.side k
def vol (A : Set Space) := volume.real (P.rect ∩ A)
def join : Box where
  lo := P.lo + Q.lo
  hi := P.hi + Q.hi
  ordered := add_le_add P.ordered Q.ordered

theorem mem {x : Space} : x ∈ P.rect ↔ ∀ k, P.lo k ≤ x k ∧ x k ≤ P.hi k :=
  ⟨fun h k => ⟨h.1 k,h.2 k⟩,fun h => ⟨fun k => (h k).1,fun k => (h k).2⟩⟩

theorem side_nn : 0 ≤ P.side j := sub_nonneg.mpr (P.ordered j)
theorem span_nn : 0 ≤ P.span := sum_nonneg fun k _ => P.side_nn k
theorem side_le : P.side j ≤ P.span := single_le_sum (fun k _ => P.side_nn k) (mem_univ j)
theorem swap : P.join Q = Q.join P := by ext <;> simp [join,add_comm]
theorem side_join : (P.join Q).side j = P.side j + Q.side j := by
  simp [join,side]; ring
theorem span_join : (P.join Q).span = P.span + Q.span := by simp [span,side_join,sum_add_distrib]
theorem pair {x y : Space} (hx : x ∈ P.rect) (hy : y ∈ Q.rect) : x+y ∈ (P.join Q).rect :=
  ⟨fun i => add_le_add (hx.1 i) (hy.1 i), fun i => add_le_add (hx.2 i) (hy.2 i)⟩

theorem compact : IsCompact P.rect := by
  have h : P.rect = (WithLp.toLp 2) '' Set.Icc P.lo P.hi := by
    ext z
    exact ⟨fun h => ⟨z.ofLp,h,rfl⟩,by rintro ⟨x,h,rfl⟩; exact h⟩
  rw [h]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

theorem finite (A : Set Space) : volume (P.rect ∩ A) ≠ ⊤ :=
  measure_ne_top_of_subset Set.inter_subset_left P.compact.measure_lt_top.ne

theorem volume_rect : volume.real P.rect = ∏ k, P.side k := by
  rw [rect,(PiLp.volume_preserving_ofLp (Fin 3)).measureReal_preimage
    measurableSet_Icc.nullMeasurableSet,← Set.pi_univ_Icc,measureReal_def,volume_pi,
    Measure.pi_pi,ENNReal.toReal_prod]
  refine prod_congr rfl fun k _ => ?_
  exact (Real.volume_real_Icc (a := P.lo k) (b := P.hi k)).trans (max_eq_left (P.side_nn k))

theorem bound (A : Set Space) : P.vol A ≤ ∏ k, P.side k :=
  (measureReal_mono Set.inter_subset_left P.compact.measure_lt_top.ne).trans_eq P.volume_rect

theorem close {x y : Space} (hx : x ∈ P.rect) (hy : y ∈ P.rect) : dist x y ≤ P.span := by
  apply le_of_sq_le_sq _ P.span_nn
  rw [EuclideanSpace.dist_sq_eq]
  have h (i : Fin 3) : dist (x i) (y i) ^2 ≤ P.side i ^2 := by
    apply pow_le_pow_left₀ dist_nonneg _ 2
    rw [Real.dist_eq,abs_le,side]
    constructor <;> linarith [(P.mem.mp hx i).1,(P.mem.mp hx i).2,
      (P.mem.mp hy i).1,(P.mem.mp hy i).2]
  refine (sum_le_sum (s := univ) (fun k _ => h k)).trans ?_
  simp only [span,Fin.sum_univ_three]
  nlinarith [mul_nonneg (P.side_nn 0) (P.side_nn 1),mul_nonneg (P.side_nn 0) (P.side_nn 2),
    mul_nonneg (P.side_nn 1) (P.side_nn 2)]

def front (t : ℝ) : Set Space := P.rect ∩ {x : Space | x j ≤ t}
def back (t : ℝ) : Set Space := P.rect ∩ {x : Space | t ≤ x j}
def lower {t : ℝ} (h : t ∈ Set.Icc (P.lo j) (P.hi j)) : Box where
  lo := P.lo
  hi k := if k = j then t else P.hi k
  ordered k := by by_cases he : k = j
                  · subst k; simpa using h.1
                  · simpa [he] using P.ordered k

def upper {t : ℝ} (h : t ∈ Set.Icc (P.lo j) (P.hi j)) : Box where
  lo k := if k = j then t else P.lo k
  hi := P.hi
  ordered k := by by_cases he : k = j
                  · subst k; simpa using h.2
                  · simpa [he] using P.ordered k

variable {t : ℝ} (h : t ∈ Set.Icc (P.lo j) (P.hi j))

theorem first : (P.lower j h).rect = P.front j t := by
  ext x
  rw [mem]
  constructor
  · intro hx
    refine ⟨P.mem.mpr (fun k => ⟨(hx k).1,(hx k).2.trans ?_⟩),by simpa [lower] using (hx j).2⟩
    by_cases he : k = j
    · subst k; simpa [lower] using h.2
    simp [lower,he]
  · rintro ⟨hx,he⟩ k
    refine ⟨hx.1 k,?_⟩
    by_cases hk : k = j
    · subst k; simpa [lower] using (show x j ≤ t from he)
    simpa [lower,hk] using hx.2 k

theorem last : (P.upper j h).rect = P.back j t := by
  ext x
  rw [mem]
  constructor
  · intro hx
    refine ⟨P.mem.mpr (fun k => ⟨le_trans ?_ (hx k).1,(hx k).2⟩),by simpa [upper] using (hx j).1⟩
    by_cases he : k = j
    · subst k; simpa [upper] using h.1
    simp [upper,he]
  · rintro ⟨hx,he⟩ k
    refine ⟨?_,hx.2 k⟩
    by_cases hk : k = j
    · subst k; simpa [upper] using (show t ≤ x j from he)
    simpa [upper,hk] using hx.1 k

theorem lower_span : (P.lower j h).span = P.span - (P.hi j-t) := by
  rw [span,span,← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ P.side (mem_univ j)]
  rw [sum_congr (s₂ := univ.erase j) (f := (P.lower j h).side) (g := P.side) rfl
    (fun k hk => by simp [side,lower,(mem_erase.mp hk).1])]
  simp [lower,side]; ring
theorem upper_span : (P.upper j h).span = P.span - (t-P.lo j) := by
  rw [span,span,← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ P.side (mem_univ j)]
  rw [sum_congr (s₂ := univ.erase j) (f := (P.upper j h).side) (g := P.side) rfl
    (fun k hk => by simp [side,upper,(mem_erase.mp hk).1])]
  simp [upper,side]; ring

end Box
end Liu.Link.BM

/-! ## Sections — Brunn–Minkowski in three dimensions by rectangular sections -/
namespace Liu.Link.BM
open Oler MeasureTheory Real Metric Finset Filter

namespace Box

variable (P Q : Box) (j : Fin 3) {A : Set Space} {t u : ℝ}
    (h : t ∈ Set.Icc (P.lo j) (P.hi j)) (g : u ∈ Set.Icc (Q.lo j) (Q.hi j))

theorem parts (ha : MeasurableSet A) :
    (P.lower j h).vol A + (P.upper j h).vol A = P.vol A := by
  have hl : t ∈ Set.Icc ((P.lower j h).lo j) ((P.lower j h).hi j) := by
    simp [lower,h.1]
  let E := (P.lower j h).upper j hl
  have hz : volume E.rect = 0 := by
    have he : volume.real E.rect = 0 := by
      rw [volume_rect]
      exact prod_eq_zero (mem_univ j) (by simp [E,side,upper,lower])
    exact (ENNReal.toReal_eq_zero_iff _ |>.mp he).resolve_right E.compact.measure_lt_top.ne
  have hd : AEDisjoint volume ((P.lower j h).rect ∩ A) ((P.upper j h).rect ∩ A) := by
    apply measure_mono_null _ hz
    unfold E
    rw [P.last j h,(P.lower j h).last j hl]
    exact fun _ hx => ⟨hx.1.1,hx.2.1.2⟩
  unfold vol
  rw [← measureReal_union₀ (((P.upper j h).compact.measurableSet.inter ha).nullMeasurableSet)
    hd ((P.lower j h).finite _) ((P.upper j h).finite _),P.first j h,P.last j h]
  congr 1
  ext x
  have hh := le_total (x j) t
  simp only [front,back,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_union]
  tauto

theorem parallel_cut (ha : MeasurableSet A) :
    ((P.lower j h).join (Q.lower j g)).vol A + ((P.upper j h).join (Q.upper j g)).vol A =
      (P.join Q).vol A := by
  have hg : t+u ∈ Set.Icc ((P.join Q).lo j) ((P.join Q).hi j) :=
    ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩
  have hf : (P.lower j h).join (Q.lower j g) = (P.join Q).lower j hg := by
    ext k <;> by_cases he : k = j <;> simp [join,lower,he]
  have hb : (P.upper j h).join (Q.upper j g) = (P.join Q).upper j hg := by
    ext k <;> by_cases he : k = j <;> simp [join,upper,he]
  rw [hf,hb]
  exact parts _ _ _ ha

def sliced (A : Set Space) (x : ℝ) := volume.real (P.front j x ∩ A)
def cap (x : ℝ) := ∏ k, ((if k = j then x else P.hi k) - P.lo k)

include h in
theorem cap_eq : volume.real (P.front j t) = P.cap j t := by
  rw [← first _ _ h,volume_rect]
  rfl

include h in
theorem sliced_diff (ha : MeasurableSet A)
    (hu : u ∈ Set.Icc (P.lo j) (P.hi j)) (htu : t ≤ u) :
    P.sliced j A t ≤ P.sliced j A u ∧
    P.sliced j A u - P.sliced j A t ≤ P.cap j u - P.cap j t := by
  have hi : P.front j t ⊆ P.front j u := fun _ hx => ⟨hx.1,le_trans hx.2 htu⟩
  have hi' : P.front j t ∩ A ⊆ P.front j u ∩ A := Set.inter_subset_inter hi (Set.Subset.refl _)
  have hm : MeasurableSet (P.front j t) := by rw [← first _ _ h]; exact (P.lower j h).compact.measurableSet
  have hn : volume (P.front j u) ≠ ⊤ := P.finite _
  have hn' : volume (P.front j u ∩ A) ≠ ⊤ := measure_ne_top_of_subset Set.inter_subset_left hn
  refine ⟨measureReal_mono hi' hn',?_⟩
  unfold sliced
  rw [← P.cap_eq j h,← P.cap_eq j hu,← measureReal_sdiff hi hm hn,
    ← measureReal_sdiff hi' (hm.inter ha) hn']
  exact measureReal_mono (fun _ hx => ⟨hx.1.1,fun h' => hx.2 ⟨h',hx.1.2⟩⟩)
    (measure_ne_top_of_subset Set.sdiff_subset hn)

theorem sliced_cont (ha : MeasurableSet A) :
    ContinuousOn (P.sliced j A) (Set.Icc (P.lo j) (P.hi j)) := by
  have hc : Continuous (P.cap j) := by
    apply continuous_finsetProd
    intro k _
    by_cases he : k = j <;> simp [he] <;> fun_prop
  intro x hx
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  have hh := tendsto_iff_dist_tendsto_zero.mp (hc.continuousWithinAt (x := x)
    (s := Set.Icc (P.lo j) (P.hi j))).tendsto
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hh
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total x y with h|h
  · obtain ⟨hl,hu⟩ := P.sliced_diff j hx ha hy h
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact hu.trans (le_abs_self _)
  obtain ⟨hl,hu⟩ := P.sliced_diff j hy ha hx h
  rw [abs_sub_comm,abs_sub_comm (P.cap j y),abs_of_nonneg (sub_nonneg.mpr hl)]
  exact hu.trans (le_abs_self _)

theorem quantile (ha : MeasurableSet A) {v : ℝ} (hv : 0 ≤ v) (hm : v ≤ P.vol A) :
    ∃ x, ∃ h : x ∈ Set.Icc (P.lo j) (P.hi j), (P.lower j h).vol A = v := by
  have hl : P.sliced j A (P.lo j) ≤ 0 := by
    refine (measureReal_mono Set.inter_subset_left (P.finite _)).trans ?_
    change volume.real (P.front j (P.lo j)) ≤ 0
    rw [P.cap_eq j ⟨le_rfl,P.ordered j⟩,cap,prod_eq_zero (mem_univ j) (by simp)]
  have hu : P.front j (P.hi j) = P.rect :=
    Set.inter_eq_self_of_subset_left fun _ h => h.2 j
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (P.ordered j) (P.sliced_cont j ha)
    (show v ∈ Set.Icc _ _ from ⟨hl.trans hv,by unfold sliced; rw [hu]; exact hm⟩)
  refine ⟨x,hx,?_⟩
  rw [vol,P.first j hx]
  exact he

end Box
end Liu.Link.BM

/-! ## Rectangles — Brunn–Minkowski in three dimensions for rectangular pieces -/
namespace Liu.Link.BM
open Oler MeasureTheory Real Metric Finset Filter


private theorem gm {a b c z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hz : 0 ≤ z) (h : z^3 ≤ a*b*c) : 3*z ≤ a+b+c := by
  obtain ⟨h₁,e₁⟩ := B.cubeRoot_spec ha
  obtain ⟨h₂,e₂⟩ := B.cubeRoot_spec hb
  obtain ⟨h₃,e₃⟩ := B.cubeRoot_spec hc
  let x := B.cubeRoot a
  let y := B.cubeRoot b
  let w := B.cubeRoot c
  have hi : z ≤ x*y*w := by
    apply (pow_le_pow_iff_left₀ hz (mul_nonneg (mul_nonneg h₁ h₂) h₃) (by decide : 3 ≠ 0)).mp
    rwa [mul_pow,mul_pow,e₁,e₂,e₃]
  have h₀ : 0 ≤ (x+y+w)*((x-y)^2 + (y-w)^2 + (w-x)^2) :=
    mul_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) (by positivity)
  change x^3 = a at e₁
  change y^3 = b at e₂
  change w^3 = c at e₃
  linarith only [h₀,hi,e₁,e₂,e₃]

private theorem mixed {a b c d e f t x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : t*x^3 ≤ a*b*c) (h₂ : t*y^3 ≤ d*e*f) :
    3*(t*x^2*y) ≤ a*b*f + a*e*c + d*b*c := by
  apply gm (by positivity) (by positivity) (by positivity) (by positivity)
  calc
    _ = (t*x^3)^2 * (t*y^3) := by ring
    _ ≤ (a*b*c)^2 * (d*e*f) := by gcongr
    _ = _ := by ring

theorem box_sum (P Q : Box) {x y t : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : t*x^3 ≤ ∏ i, P.side i) (h₂ : t*y^3 ≤ ∏ i, Q.side i) :
    t*(x+y)^3 ≤ ∏ i, (P.join Q).side i := by
  simp only [Fin.prod_univ_three,Box.side_join] at h₁ h₂ ⊢
  have h := mixed (P.side_nn _) (P.side_nn _) (P.side_nn _) (Q.side_nn _) (Q.side_nn _)
    (Q.side_nn _) ht hx hy h₁ h₂
  have k := mixed (Q.side_nn _) (Q.side_nn _) (Q.side_nn _) (P.side_nn _) (P.side_nn _)
    (P.side_nn _) ht hy hx h₂ h₁
  linarith only [h,k,h₁,h₂]

def Wide (A B D : Set Space) (δ : ℝ) : Prop :=
  ∀ p ∈ A, ∀ q ∈ B, ∀ z : Space, dist z (p+q) ≤ 12*δ → z ∈ D

theorem Wide.swap {A B D : Set Space} {δ : ℝ} (h : Wide A B D δ) : Wide B A D δ := by
  intro p hp q hq z hz
  exact h q hq p hp _ (by rwa [add_comm q p])

variable {A B D : Set Space} {x y t δ : ℝ} {P Q : Box}

theorem base (h : Wide A B D δ) (hs : P.span + Q.span ≤ 12*δ)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t)
    (ha : t*x^3 ≤ P.vol A) (hb : t*y^3 ≤ Q.vol B) :
    t*(x+y)^3 ≤ (P.join Q).vol D := by
  rcases ht.eq_or_lt with h₀|h₀
  · rw [← h₀,zero_mul]; exact measureReal_nonneg
  have ne {R : Box} {U : Set Space} {u : ℝ} (hu : 0 < u) (hu' : t*u^3 ≤ R.vol U) :
      (R.rect ∩ U).Nonempty := by
    by_contra! hh
    rw [Box.vol,hh,measureReal_empty] at hu'
    exact (not_lt_of_ge hu') (by positivity)
  obtain ⟨p,hp,hp'⟩ := ne hx ha
  obtain ⟨q,hq,hq'⟩ := ne hy hb
  have sub : (P.join Q).rect ⊆ D := by
    intro z hz
    apply h p hp' q hq'
    exact ((P.join Q).close hz (P.pair Q hp hq)).trans (by rwa [Box.span_join])
  rw [Box.vol,Set.inter_eq_self_of_subset_left sub,Box.volume_rect]
  exact box_sum _ _ ht hx.le hy.le (ha.trans (P.bound _)) (hb.trans (Q.bound _))

end Liu.Link.BM

/-! ## Bisection — Brunn–Minkowski in three dimensions by bisection -/
namespace Liu.Link.BM
open Oler MeasureTheory Real Metric Finset Filter

variable {δ x y t : ℝ} {A B D : Set Space} {P Q : Box} {k : ℕ}

def AtScale (δ : ℝ) (k : ℕ) : Prop :=
  ∀ {A B D : Set Space} {P Q : Box} {x y t : ℝ},
    MeasurableSet A → MeasurableSet B → MeasurableSet D → Wide A B D δ →
    P.span + Q.span ≤ k*δ → 0 < x → 0 < y → 0 ≤ t →
    t*x^3 ≤ P.vol A → t*y^3 ≤ Q.vol B → t*(x+y)^3 ≤ (P.join Q).vol D

theorem share {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (ht : 0 ≤ t)
    (hh : t*x^3 ≤ a+b) : ∃ u, 0 ≤ u ∧ u ≤ t ∧ u*x^3 ≤ a ∧ (t-u)*x^3 ≤ b := by
  by_cases h : t*x^3 ≤ a
  · exact ⟨t,ht,le_rfl,h,by simpa using hb⟩
  have hu : 0 < x^3 := by positivity
  have he := div_mul_cancel₀ a hu.ne'
  exact ⟨a/x^3,div_nonneg ha hu.le,(div_le_iff₀ hu).mpr (le_of_not_ge h),he.le,
    by linarith only [hh,he]⟩

theorem cut_step (ih : AtScale δ k)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D) (h : Wide A B D δ)
    (hs : P.span + Q.span ≤ (k:ℝ)*δ+δ) (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t)
    (ha : t*x^3 ≤ P.vol A) (hb : t*y^3 ≤ Q.vol B)
    (j : Fin 3) (hj : 2*δ < P.side j) :
    t*(x+y)^3 ≤ (P.join Q).vol D := by
  let c := (P.lo j + P.hi j)/2
  have hc : c ∈ Set.Icc (P.lo j) (P.hi j) := by
    unfold c
    constructor <;> linarith [P.ordered j]
  have he := P.parts j hc hA
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ := share (a := (P.lower j hc).vol A) (b := (P.upper j hc).vol A)
    measureReal_nonneg measureReal_nonneg hx ht (ha.trans_eq he.symm)
  obtain ⟨d,hd,hd'⟩ := Q.quantile j hB (mul_nonneg h₁ (pow_nonneg hy.le 3))
    ((mul_le_mul_of_nonneg_right h₂ (pow_nonneg hy.le 3)).trans hb)
  have he' : (t-u)*y^3 ≤ (Q.upper j hd).vol B := by
    linarith only [Q.parts j hd hB,hd',hb]
  have hleft : (P.lower j hc).span + (Q.lower j hd).span ≤ k*δ := by
    rw [Box.lower_span,Box.lower_span]
    unfold c
    unfold Box.side at hj
    linarith only [hs,hj,hd.2]
  have hright : (P.upper j hc).span + (Q.upper j hd).span ≤ k*δ := by
    rw [Box.upper_span,Box.upper_span]
    unfold c
    unfold Box.side at hj
    linarith only [hs,hj,hd.1]
  have h₅ := ih hA hB hD h hleft hx hy h₁ h₃ hd'.ge
  have h₆ := ih hA hB hD h hright hx hy (sub_nonneg.mpr h₂) h₄ he'
  rw [← P.parallel_cut Q j hc hd hD]
  linarith only [h₅,h₆]

theorem short (P : Box) (h : ¬∃ j, 2*δ < P.side j) : P.span ≤ 6*δ := by
  push Not at h
  rw [Box.span,Fin.sum_univ_three]
  linarith [h 0,h 1,h 2]

theorem recursion (hd : 0 < δ) (k : ℕ) : AtScale δ k := by
  induction k with
  | zero =>
    intro A B D P Q x y t _ _ _ h hs hx hy ht ha hb
    simp only [Nat.cast_zero,zero_mul] at hs
    exact base h (by linarith) hx hy ht ha hb
  | succ k ih =>
    intro A B D P Q x y t hA hB hD h hs hx hy ht ha hb
    rw [Nat.cast_succ,add_mul,one_mul] at hs
    by_cases hp : ∃ j, 2*δ < P.side j
    · obtain ⟨j,hj⟩ := hp
      exact cut_step ih hA hB hD h hs hx hy ht ha hb j hj
    by_cases hq : ∃ j, 2*δ < Q.side j
    · obtain ⟨j,hj⟩ := hq
      rw [add_comm x y,P.swap Q]
      exact cut_step ih hB hA hD h.swap (by rwa [add_comm Q.span]) hy hx ht hb ha j hj
    exact base h (by linarith [short P hp,short Q hq]) hx hy ht ha hb

theorem enclose (hA : IsCompact A) : ∃ P : Box, A ⊆ P.rect := by
  obtain ⟨c,hc⟩ := hA.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  let P : Box := ⟨fun _ => -|c|,fun _ => |c|,fun _ => neg_le_self (abs_nonneg _)⟩
  refine ⟨P,fun p hp => P.mem.mpr fun j => ?_⟩
  exact abs_le.mp ((PiLp.norm_apply_le p j).trans ((hc p hp).trans (le_abs_self _)))

theorem outer (hA : IsCompact A) (hB : IsCompact B) (hd : 0 < δ)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t)
    (ha : t*x^3 ≤ volume.real A) (hb : t*y^3 ≤ volume.real B) :
    t*(x+y)^3 ≤ volume.real (cthickening (12*δ) (A+B)) := by
  obtain ⟨P,hP⟩ := enclose hA
  obtain ⟨Q,hQ⟩ := enclose hB
  have hh : Wide A B (cthickening (12*δ) (A+B)) δ := fun p hp q hq z hz =>
    mem_cthickening_of_dist_le _ _ _ _ ⟨p,hp,q,hq,rfl⟩ hz
  have hc : IsCompact (cthickening (12*δ) (A+B)) := (hA.add hB).cthickening
  obtain ⟨k,hk⟩ := exists_nat_ge ((P.span+Q.span)/δ)
  refine le_trans (recursion hd k hA.measurableSet hB.measurableSet hc.measurableSet
    hh ((div_le_iff₀ hd).mp hk) hx hy ht ?_ ?_)
    (measureReal_mono Set.inter_subset_right hc.measure_lt_top.ne)
  · rwa [Box.vol,Set.inter_eq_self_of_subset_right hP]
  · rwa [Box.vol,Set.inter_eq_self_of_subset_right hQ]

theorem translated (hA : IsCompact A) (hB : IsCompact B) (ha : A.Nonempty) :
    volume.real B ≤ volume.real (A+B) := by
  obtain ⟨p,hp⟩ := ha
  have he : volume.real (p +ᵥ B) = volume.real B := by
    rw [measureReal_def,measure_vadd]; rfl
  rw [← he]
  apply measureReal_mono _ (hA.add hB).measure_lt_top.ne
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨p,hp,q,hq,rfl⟩

/-- For any two nonempty compact sets, t allows a change of volume units. -/
theorem compact_sum (hA : IsCompact A) (hB : IsCompact B) (neA : A.Nonempty) (neB : B.Nonempty)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ha : t*x^3 ≤ volume.real A) (hb : t*y^3 ≤ volume.real B) :
    t*(x+y)^3 ≤ volume.real (A+B) := by
  rcases hx.eq_or_lt with h|hx
  · rw [← h,zero_add]
    exact hb.trans (translated hA hB neA)
  rcases hy.eq_or_lt with h|hy
  · rw [← h,add_zero,add_comm A B]
    exact ha.trans (translated hB hA neB)
  have hh : Tendsto (fun δ : ℝ => 12*δ) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Continuous (fun δ : ℝ => 12*δ) := by fun_prop
    simpa using (ht'.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
  apply ge_of_tendsto ((ENNReal.tendsto_toReal (hA.add hB).measure_lt_top.ne).comp
    ((tendsto_measure_cthickening_of_isCompact (hA.add hB)).comp hh))
  filter_upwards [self_mem_nhdsWithin] with δ hd
  exact outer hA hB hd hx hy ht ha hb

end Liu.Link.BM

namespace Liu.Link
open Oler MeasureTheory Real Metric

theorem brunn : BrunnBall := by
  intro K hk _ hn s x y hs hx hy ha hb
  have hp := B.rho_pos
  rw [mul_comm B.rho] at ha hb ⊢
  rw [← div_le_iff₀ hp,div_eq_inv_mul] at ha hb ⊢
  exact BM.compact_sum hk (isCompact_closedBall _ _) hn ⟨_,mem_closedBall_self hs⟩
    hx hy (inv_nonneg.mpr hp.le) ha hb

end Liu.Link
