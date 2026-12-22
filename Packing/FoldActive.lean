module

public import Packing.FoldMarks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## FoldReserve — Simultaneous domination and radius-five support of shallow compensation after folding -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Oler.Edge Oler.Circular

def shallowSet (a : HalfPacking) := a.S.image loc

theorem shallow_data (a : HalfPacking) (hp : p ∈ shallowSet a) :
    p ∈ a.X ∧ 0 ≤ level p ∧ level p < 1/2 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  rw [level_loc]
  exact ⟨mem_image_of_mem loc (mem_union_left a.G hq),a.low q hq⟩

theorem folded_reserve (a : HalfPacking) (hw : WeightedKissing) (hy : UnitSet a.Y)
    (hl : (mesh a.Y hy).Laws) :
    ∃ g : Space → Measure Space, (∀ p, IsFiniteMeasure (g p)) ∧
      (∑ p ∈ shallowSet a, g p) ≤ (budget a.Y hy hl).map fold ∧
      ∀ p ∈ shallowSet a, charge (level p) ≤ (g p).real Set.univ ∧
        ∀ᵐ y ∂g p, dist p y ≤ 5 := by
  obtain ⟨f,hf,hg⟩ := simultaneous a hw hy hl (Finset.Subset.refl _)
  let g := fun p : Space => if p ∈ shallowSet a then (f (Euclid.splitSpace p)).map fold else 0
  have he (q : Point) (hq : q ∈ a.S) : g (loc q) = (f q).map fold := by
    unfold g
    rw [ite_eq_left (show loc q ∈ shallowSet a from mem_image_of_mem loc hq)]
    simp [loc]
  refine ⟨g,?_,?_,?_⟩
  · intro p
    by_cases hp : p ∈ shallowSet a
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      have := (hg q hq).1
      rw [he q hq]
      infer_instance
    simp only [g,ite_eq_right hp]
    infer_instance
  · have hu := Measure.map_mono hf fold_lipschitz.continuous.measurable
    rw [push_sum] at hu
    rw [shallowSet,sum_image Oler.loc_inj.injOn,sum_congr rfl he]
    exact hu
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  rw [he q hq,level_loc,fold_total]
  refine ⟨(hg q hq).2.2.1,?_⟩
  have hs : ∀ᵐ y ∂f q, dist y (loc q) ≤ 5 :=
    (hg q hq).2.2.2.mono fun _ hh => (dist_comm ..).trans_le hh
  have ht := fold_ae hs
  rw [fold_right (by rw [level_loc]; exact (a.low q hq).1)] at ht
  exact ht.mono fun _ hh => (dist_comm ..).trans_le hh

end Liu.Fold.Chamber.Split

/-! ## FoldFrame — Pulling a finite configuration in a supporting half-space back to reflection coordinates -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Oler.Edge Oler.Circular Oler.Rays Flat Flat.Charts

theorem frame_exists (x : Space) (hn : ‖z‖ = 1) :
    ∃ f : Space ≃ᵢ Space, MeasurePreserving f volume volume ∧
      ∀ p, height x z (f p) = level p := by
  let u := (ℝ ∙ (pole-z))ᗮ.reflection
  have he : u pole = z := Submodule.reflection_sub (pole_norm.trans hn.symm)
  refine ⟨u.toIsometryEquiv.trans (IsometryEquiv.addRight x),
    (measurePreserving_add_right volume x).comp u.measurePreserving,?_⟩
  intro p
  obtain ⟨⟨a,w⟩,rfl⟩ := Euclid.splitSpace.symm.surjective p
  change ⟪u (loc (a,w)) + x - x,z⟫ = level (loc (a,w))
  rw [add_sub_cancel_right,← he,u.inner_map_map,axis_coord,level_loc]

theorem pack_upper (hy : UnitSet Y) (hh : ∀ p ∈ Y, 0 ≤ level p) :
    ∃ a : HalfPacking, a.X = Y ∧ shallowSet a = Y.filter (fun p => level p < 1/2) := by
  let P := Y.image Euclid.splitSpace
  let S := P.filter fun p => p.1 < 1/2
  let G := P.filter fun p => ¬ p.1 < 1/2
  have he : S ∪ G = P := filter_union_filter_not_eq ..
  have h₁ : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < 1/2 := by
    intro p hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact ⟨hh q hq,ht⟩
  have h₂ : ∀ p ∈ G, 1/2 ≤ p.1 := fun _ hp => le_of_not_gt (mem_filter.mp hp).2
  have h₃ : Packing (↑(S ∪ G) : Set Point) := by
    rw [he]
    intro p hp q hq hn
    obtain ⟨p,hpy,rfl⟩ := mem_image.mp hp
    obtain ⟨q,hqy,rfl⟩ := mem_image.mp hq
    rw [Euclid.split_sq]
    exact hy hpy hqy (fun h => hn (congrArg _ h))
  let a : HalfPacking := ⟨S,G,h₁,h₂,h₃⟩
  have hu : a.X = Y := by
    change (S ∪ G).image loc = Y
    rw [he]
    unfold P
    rw [image_image]
    simp [loc,Function.comp_def]
  refine ⟨a,hu,?_⟩
  ext p
  constructor
  · intro hp
    have hd := shallow_data a hp
    exact mem_filter.mpr ⟨hu ▸ hd.1,hd.2.2⟩
  intro hp
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  exact mem_image.mpr ⟨Euclid.splitSpace p,mem_filter.mpr ⟨mem_image_of_mem _ hp,ht⟩,
    Euclid.splitSpace.symm_apply_apply p⟩

end Liu.Fold.Chamber.Split

/-! ## FoldContact — Preserving the reflected kissing deficit pointwise in the folded loss measure -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Oler.Edge Oler.Circular

def ContactData (Y : Finset Space) (d : Space → ℝ) (Δ : Measure Space) : Prop :=
  ∃ (a : HalfPacking) (f : Space ≃ᵢ Space), a.X.image f = Y ∧ (∀ p, d (f p) = level p) ∧
    ∀ p ∈ a.X, b*kappa a.Y p ≤ Δ.real {f p}

theorem budget_contact (hp : p ∈ Y) :
    b*kappa Y p ≤ (budget Y hy hl).real {p} := by
  have h := keeps_contact hy hl (Finset.Subset.refl _) (measurableSet_singleton p)
    (by simp : volume ({p} : Set Space) ≠ ⊤)
  rw [sum_eq_single_of_mem p hp,atom_eval _ (measurableSet_singleton _),
    ite_eq_left (Set.mem_singleton _),mul_one] at h
  · exact h
  intro q _ hn
  simp [atom_eval _ (measurableSet_singleton p),hn]

theorem standard_contact (a : HalfPacking) (hy : UnitSet a.Y) (hl : (mesh a.Y hy).Laws) :
    ContactData a.X level ((budget a.Y hy hl).map fold) := by
  refine ⟨a,IsometryEquiv.refl Space,?_,fun _ => rfl,?_⟩
  · exact image_id
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have hx : loc q ∈ a.Y := mem_image_of_mem loc (mem_union_left _ hq)
  have hh : fold (loc q) = loc q := fold_right (by rw [level_loc];exact a.heights q hq)
  have hn : fold ⁻¹' ({loc q} : Set Space) ⊆ {loc q,Oler.turn (loc q)} := by
    intro x hx
    have he : fold x = loc q := hx
    rcases le_total 0 (level x) with ht|ht
    · rw [fold_right ht] at he
      exact Or.inl he
    rw [fold_left ht] at he
    exact Or.inr (show x = Oler.turn (loc q) by rw [← he,turn_turn])
  change _ ≤ ((budget a.Y hy hl).map fold).real {loc q}
  rw [measureReal_def,Measure.map_apply fold_lipschitz.continuous.measurable (measurableSet_singleton _)]
  have hf : volume (fold ⁻¹' ({loc q} : Set Space)) ≠ ⊤ :=
    measure_ne_top_of_subset hn (Set.finite_singleton _ |>.insert _ |>.isCompact |>.measure_lt_top |>.ne)
  exact (budget_contact hy hl hx).trans (measureReal_mono
    (Set.singleton_subset_iff.mpr (show loc q ∈ fold ⁻¹' ({loc q} : Set Space) from hh))
    (budget_finite hy hl hf))

theorem ContactData.move {d e : Space → ℝ} {Δ : Measure Space} (h : ContactData Y d Δ)
    (f : Space ≃ᵢ Space) (hd : ∀ p, e (f p) = d p) : ContactData (Y.image f) e (Δ.map f) := by
  obtain ⟨a,g,rfl,hg,hh⟩ := h
  refine ⟨a,g.trans f,by rw [image_image];rfl,fun p => (hd _).trans (hg p),?_⟩
  intro p hp
  change _ ≤ (Δ.map f).real {f (g p)}
  rw [measureReal_def,Measure.map_apply f.continuous.measurable (measurableSet_singleton _),
    show f ⁻¹' ({f (g p)} : Set Space) = {g p} by ext x; simp [f.injective.eq_iff]]
  exact hh p hp

end Liu.Fold.Chamber.Split

/-! ## FoldData — Half-space data from compensation, common loss, marks and window balance -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Oler.Edge Oler.Circular

theorem fold_count (J : Finset Grid) (p : Space) :
    (J.filter fun j => dist (fold (Flat.point j)) p ≤ 2).card ≤ 2 * Flat.multiplicity 2 := by
  let A := J.filter fun j => dist (Flat.point j) p ≤ 2
  let B := J.filter fun j => dist (Flat.point j) (Oler.turn p) ≤ 2
  have hs : (J.filter fun j => dist (fold (Flat.point j)) p ≤ 2) ⊆ A ∪ B := by
    intro j hj
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    rcases le_total 0 (level (Flat.point j)) with h|h
    · rw [fold_right h] at hd
      exact mem_union_left _ (mem_filter.mpr ⟨hj,hd⟩)
    rw [fold_left h] at hd
    have he : dist (Oler.turn (Oler.turn (Flat.point j))) (Oler.turn p) ≤ 2 :=
      (turnLinear.dist_map _ _).trans_le hd
    rw [turn_turn] at he
    exact mem_union_right _ (mem_filter.mpr ⟨hj,he⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add (Flat.count J p 2) (Flat.count J (Oler.turn p) 2)))

structure Window (Y S : Finset Space) (U : Set Space) (d : Space → ℝ) where
  J : Finset Grid
  M : Grid → LocalMark
  size : ∀ j, (M j).scale ≤ scaleBound
  radius : ∀ j, (M j).r = 10
  localCount : ∀ p : Space, (J.filter fun j => dist (M j).q p ≤ 2).card ≤ 2 * Flat.multiplicity 2
  Δ : Measure Space
  contact : ContactData Y d Δ
  ξ : Space → Measure Space
  finite : ∀ p, IsFiniteMeasure (ξ p)
  dominates : (∑ p ∈ S, ξ p) ≤ Δ
  reserve : ∀ p ∈ S, charge (d p) ≤ (ξ p).real Set.univ ∧ ∀ᵐ y ∂ξ p, dist p y ≤ 5
  identity : (posSum J M + ENNReal.ofReal rho • (volume.restrict U + volume.restrict U)) +
      credit S = (negSum J M + (credit Y + credit Y)) + Δ

theorem credit_count (a : HalfPacking) :
    (credit a.Y).map fold + credit (shallowSet a) = credit a.X + credit a.X := by
  apply Measure.ext
  intro F hf
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((credit a.Y).map fold + credit (shallowSet a)).real F = (credit a.X + credit a.X).real F
  rw [measureReal_add_apply,measureReal_add_apply,credit_real _ hf,credit_real _ hf]
  have hm := hf.preimage fold_lipschitz.continuous.measurable
  have he : ((credit a.Y).map fold).real F = (credit a.Y).real (fold ⁻¹' F) := by
    rw [measureReal_def,Measure.map_apply fold_lipschitz.continuous.measurable hf,measureReal_def]
  rw [he,credit_real _ hm]
  simp only [Oler.Local.count,sums,atom_eval _ hf,atom_eval _ hm,Set.mem_preimage,shallowSet,
    sum_image Oler.loc_inj.injOn]
  have ht := reflect_count a (fun p => if p ∈ F then (1:ℝ) else 0)
  linarith only [ht]

theorem standard_window (a : HalfPacking) (hw : WeightedKissing)
    (hs : SaturatedScores Marchal.hminus) :
    Nonempty (Window a.X (shallowSet a) upperHalf level) := by
  let cy := Link.certified hw hs a.packingY
  let ly := Link.mesh_laws hw hs a.packingY
  obtain ⟨g,hg,hd,hr⟩ := folded_reserve a hw a.packingY ly
  refine ⟨⟨fineSet a.Y,folded a.packingY cy,folded_scale a.packingY cy,
    fun _ => rfl,fold_count (fineSet a.Y),
    (budget a.Y a.packingY ly).map fold,standard_contact a a.packingY ly,g,hg,hd,hr,?_⟩⟩
  rw [folded_measure a.packingY ly cy (Finset.Subset.refl _),← credit_count a]
  ac_rfl

end Liu.Fold.Chamber.Split

/-! ## FoldMove — Isometric transport of window components compatible with the original hat functions -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


variable (f : Space ≃ᵢ Space)

theorem iso_total (μ : Measure Space) : (μ.map f).real Set.univ = μ.real Set.univ := by
  rw [measureReal_def,Measure.map_apply f.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ,measureReal_def]

theorem iso_ae {μ : Measure Space} (h : ∀ᵐ x ∂μ, dist x z ≤ r) :
    ∀ᵐ x ∂μ.map f, dist x (f z) ≤ r := by
  apply (ae_map_iff f.continuous.measurable.aemeasurable
    (show MeasurableSet {x | dist x (f z) ≤ r} from measurableSet_closedBall)).mpr
  simpa only [f.dist_eq] using h

def isoMark (M : LocalMark) : LocalMark where
  plus := M.plus.map f
  minus := M.minus.map f
  fp := inferInstance
  fm := inferInstance
  zero := by rw [iso_total,iso_total,M.zero]
  q := f M.q
  r := M.r
  nn := M.nn
  left := iso_ae f M.left
  right := iso_ae f M.right

theorem iso_scale (M : LocalMark) : (isoMark f M).scale = M.scale := by
  simp only [LocalMark.scale,isoMark,iso_total]

theorem iso_sum {α : Type} (P : Finset α) (g : α → Measure Space) :
    (∑ i ∈ P, g i).map f = ∑ i ∈ P, (g i).map f := by
  apply Measure.ext
  intro A ha
  simp only [Measure.map_apply f.continuous.measurable ha,_root_.sum_apply]

theorem iso_credit (Y : Finset Space) : (credit Y).map f = credit (Y.image f) := by
  rw [credit,credit,iso_sum,sum_image f.injective.injOn]
  simp only [Measure.map_dirac]

variable {d e : Space → ℝ} {D : Set Space}

def Window.move (h : MeasurePreserving f volume volume) (hD : MeasurableSet D)
    (he : f ⁻¹' D = U) (hd : ∀ p, e (f p) = d p) (w : Window Y S U d) :
    Window (Y.image f) (S.image f) D e where
  J := w.J
  M j := isoMark f (w.M j)
  size j := (iso_scale f _).trans_le (w.size j)
  radius := w.radius
  localCount p := by
    have h := w.localCount (f.symm p)
    have he (q : Space) : dist (f q) p = dist q (f.symm p) := by
      conv_lhs => rhs; rw [← f.apply_symm_apply p]
      exact f.dist_eq _ _
    simpa only [isoMark,he] using h
  Δ := w.Δ.map f
  contact := w.contact.move f hd
  ξ p := (w.ξ (f.symm p)).map f
  finite p := by
    have := w.finite (f.symm p)
    infer_instance
  dominates := by
    have hd' := Measure.map_mono w.dominates f.continuous.measurable
    rw [iso_sum] at hd'
    rw [sum_image f.injective.injOn]
    simpa only [f.symm_apply_apply] using hd'
  reserve := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rw [hd,f.symm_apply_apply,iso_total]
    have hs : ∀ᵐ y ∂w.ξ q, dist y q ≤ 5 :=
      (w.reserve q hq).2.mono fun _ hy => (dist_comm ..).trans_le hy
    exact ⟨(w.reserve q hq).1,(iso_ae f hs).mono fun _ hy => (dist_comm ..).trans_le hy⟩
  identity := by
    have hm := congrArg (Measure.map f) w.identity
    have hv := (h.restrict_preimage hD).map_eq
    rw [he] at hv
    simp only [Measure.map_add _ _ h.measurable,Measure.map_smul _ h.measurable.aemeasurable,
      hv,iso_credit,posSum,negSum,iso_sum] at hm
    exact hm

end Liu.Fold.Chamber.Split

/-! ## FoldChart — Half-space windows from supporting planes and finite unit-separated sets -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Oler.Circular Flat Flat.Charts

def shallow (Y : Finset Space) (x z : Space) :=
  Y.filter fun p => height x z p < 1/2

theorem half_window (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hy : UnitSet Y) (hn : ‖z‖ = 1) (h : ∀ p ∈ Y, 0 ≤ height x z p) :
    Nonempty (Window Y (shallow Y x z) (half x z) (height x z)) := by
  obtain ⟨f,hf,hd⟩ := frame_exists x hn
  let X := Y.image f.symm
  have hh : ∀ p ∈ X, 0 ≤ level p := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rw [← hd,f.apply_symm_apply]
    exact h q hq
  obtain ⟨a,hx,hS⟩ := pack_upper (Circular.unit_image hy f.symm) hh
  obtain ⟨w⟩ := standard_window a hw hs
  have hm : MeasurableSet (half x z) :=
    (isClosed_le continuous_const (show Continuous (height x z) by unfold height; fun_prop)).measurableSet
  have he : f ⁻¹' half x z = upperHalf := by
    ext p
    change 0 ≤ height x z (f p) ↔ 0 ≤ level p
    rw [hd]
  have hs₁ : X.image f = Y := by
    unfold X
    rw [image_image]
    simp [Function.comp_def]
  have hs₂ : (shallowSet a).image f = shallow Y x z := by
    rw [hS,shallow]
    change (X.filter _).image f = Y.filter _
    conv_rhs => rw [← hs₁]
    ext p
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨q,⟨hq,hl⟩,rfl⟩
      exact ⟨⟨q,hq,rfl⟩,by rwa [hd]⟩
    rintro ⟨⟨q,hq,rfl⟩,hl⟩
    rw [hd] at hl
    exact ⟨q,⟨hq,hl⟩,rfl⟩
  have v := w.move f hf hm he hd
  rw [hx,hs₁,hs₂] at v
  exact ⟨v⟩

end Liu.Fold.Chamber.Split

/-! ## FoldTest — Test identity, integrability and shallow loss bounds for any supporting half-space -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


variable {d : Space → ℝ} (w : Window Y S U d) {L : ℝ}

theorem Window.integral (hL : 0 < L) (i : Grid) :
    Integrable (fun p => hat L p i) w.Δ ∧
    ∑ j ∈ w.J, (w.M j).test L i =
      2*(∑ p ∈ Y, hat L p i) - (∑ p ∈ S, hat L p i) -
        2*√2*inside U L i + ∫ p, hat L p i ∂w.Δ := by
  have h₁ := test_integrable L i (posSum w.J w.M)
  have h₂ := test_integrable L i (negSum w.J w.M)
  have h₃ := test_integrable L i (credit Y)
  have hs := test_integrable L i (credit S)
  have hu := (Flat.hat_integrable hL i).restrict (s := U)
  have h₄ := (hu.add_measure hu).smul_measure (ENNReal.ofReal_ne_top (r := rho))
  have h₅ : Integrable (fun p => hat L p i) w.Δ := by
    apply ((h₁.add_measure h₄).add_measure hs).mono_measure
    rw [w.identity]
    exact Measure.le_add_left le_rfl
  have hi := congrArg (fun μ : Measure Space => ∫ p, hat L p i ∂μ) w.identity
  rw [integral_add_measure (h₁.add_measure h₄) hs,integral_add_measure h₁ h₄,
    integral_add_measure (h₂.add_measure (h₃.add_measure h₃)) h₅,
    integral_add_measure h₂ (h₃.add_measure h₃),integral_add_measure h₃ h₃,
    integral_smul_measure,integral_add_measure hu hu,
    ENNReal.toReal_ofReal (show 0 ≤ rho by linarith [rho_bounds.1]),smul_eq_mul,
    credit_hat,credit_hat] at hi
  refine ⟨h₅,?_⟩
  rw [← net_hat,inside]
  unfold rho at hi
  linarith only [hi]

theorem Window.payment (hL : 0 < L) (i : Grid) :
    ∑ p ∈ S, max 0 (hat L p i - 9/L) * charge (d p) ≤ ∫ p, hat L p i ∂w.Δ := by
  have := w.finite
  refine test_weights _ _ w.dominates _ _ _ (w.integral hL i).1
    (Eventually.of_forall (fun _ => hat_nn ..)) (fun p hp => (w.reserve p hp).1)
    (fun _ _ => le_max_left ..) ?_
  exact fun p hp => (w.reserve p hp).2.mono fun _ hy => Liu.Fold.localized hL hy i

end Liu.Fold.Chamber.Split

/-! ## FoldBins — Reindexing marks from all orientations on a common fine grid without changing test sums -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Flat

def cell (p : Space) : Grid := fun k => ⌊p k⌋

theorem cell_close (p : Space) : dist p (point (cell p)) ≤ 2 := by
  have h (k : Fin 3) : dist (p k) ((point (cell p)) k) ^ 2 ≤ 1 := by
    change dist (p k) (⌊p k⌋:ℝ) ^ 2 ≤ 1
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    nlinarith [Int.floor_le (p k),Int.lt_floor_add_one (p k)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith [h 0,h 1,h 2]

namespace Window
variable {d : Space → ℝ} (w : Window Y S U d) {L : ℝ} {j k : Grid}

def label (k : Grid) := cell (w.M k).q
def bins := w.J.image w.label
def bucket (j : Grid) := w.J.filter fun k => w.label k = j

theorem bucket_close (hk : k ∈ w.bucket j) : dist (w.M k).q (point j) ≤ 2 := by
  rw [← (mem_filter.mp hk).2]
  exact cell_close _

theorem bucket_count (j : Grid) : (w.bucket j).card ≤ 2*Flat.multiplicity 2 :=
  le_trans (card_le_card (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,w.bucket_close h⟩))
    (w.localCount (point j))

theorem bucket_range (hk : k ∈ w.bucket j) (hp : dist p (w.M k).q ≤ (w.M k).r) :
    dist p (point j) ≤ 12 := by
  rw [w.radius] at hp
  linarith [w.bucket_close hk,dist_triangle p (w.M k).q (point j)]

def gather (j : Grid) : LocalMark where
  plus := posSum (w.bucket j) w.M
  minus := negSum (w.bucket j) w.M
  fp := inferInstance
  fm := inferInstance
  zero := by
    rw [posSum,negSum,Reflected.eval_sum,Reflected.eval_sum]
    exact sum_congr rfl fun k _ => (w.M k).zero
  q := point j
  r := 12
  nn := by norm_num
  left := ae_finsetSum_measure_iff.mpr fun k hk => (w.M k).left.mono fun _ h => w.bucket_range hk h
  right := ae_finsetSum_measure_iff.mpr fun k hk => (w.M k).right.mono fun _ h => w.bucket_range hk h

theorem gather_test (j i : Grid) (L : ℝ) :
    (w.gather j).test L i = ∑ k ∈ w.bucket j, (w.M k).test L i :=
  net_hat w.M _ L i

theorem total {J : Finset Grid} (hj : w.bins ⊆ J) (L : ℝ) (i : Grid) :
    ∑ j ∈ J, (w.gather j).test L i = ∑ k ∈ w.J, (w.M k).test L i := by
  simp only [gather_test]
  exact sum_fiberwise_of_maps_to (g := w.label)
    (fun k hk => hj (mem_image_of_mem _ hk)) (fun k => (w.M k).test L i)

end Window

end Liu.Fold.Chamber.Split

/-! ## FoldActive — Discarding inactive coarse windows and bounding the scale at each fine grid site -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Flat

def groupBound := (↑(2 * Flat.multiplicity 2) : ℝ) * (2*scaleBound)

theorem groupBound_nn : 0 ≤ groupBound :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num) scaleBound_nn)

def nullMark : LocalMark where
  plus := 0
  minus := 0
  fp := inferInstance
  fm := inferInstance
  zero := rfl
  q := 0
  r := 0
  nn := by norm_num
  left := by simp
  right := by simp

theorem null_scale : nullMark.scale = 0 := by simp [nullMark,LocalMark.scale]

theorem null_test (L : ℝ) (i : Grid) : nullMark.test L i = 0 := by
  simp [Mark.test,nullMark]

namespace Window
variable {d : Space → ℝ} (w : Window Y S U d) {L : ℝ} {j i : Grid}

theorem gather_bound (j : Grid) : (w.gather j).scale ≤ groupBound := by
  have he : (w.gather j).scale = ∑ k ∈ w.bucket j,
      ((w.M k).plus.real Set.univ + (w.M k).minus.real Set.univ)*(√3*12) := by
    simp only [LocalMark.scale,gather,posSum,negSum,Reflected.eval_sum,← sum_add_distrib,sum_mul]
  rw [he]
  refine le_trans (sum_le_sum (g := fun _ => 2*scaleBound) fun k _ => ?_) ?_
  · have h := w.size k
    rw [LocalMark.scale,w.radius] at h
    linarith only [h,scaleBound_nn]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (w.bucket_count j))
    (mul_nonneg (by norm_num) scaleBound_nn)

def active (L : ℝ) (j i : Grid) :=
  if dist (point i) (L⁻¹ • point j) ≤ 3 then w.gather j else nullMark

theorem active_test (hl : 12 ≤ L) (j i : Grid) :
    (w.active L j i).test L i = (w.gather j).test L i := by
  unfold active
  split
  · rfl
  rename_i hn
  have hp : 0 < L := by linarith
  have hv (p : Space) (h : dist p (point j) ≤ 12) : hat L p i = 0 := by
    by_contra h₀
    apply hn
    have hh := Flat.hat_range hp (lt_of_le_of_ne (hat_nn ..) (Ne.symm h₀))
    have hd := dist_triangle (L • point i) p (point j)
    have ht : dist (L • point i) (L • (L⁻¹ • point j)) ≤ 3*L := by
      rw [smul_inv_smul₀ hp.ne']
      linarith
    rw [dist_smul₀,Real.norm_of_nonneg hp.le] at ht
    exact le_of_mul_le_mul_left (ht.trans_eq (mul_comm ..)) hp
  rw [null_test,Mark.test,integral_eq_zero_of_ae
    ((w.gather j).left.mono fun p h => hv p h),integral_eq_zero_of_ae
    ((w.gather j).right.mono fun p h => hv p h),sub_zero]

end Window

end Liu.Fold.Chamber.Split
