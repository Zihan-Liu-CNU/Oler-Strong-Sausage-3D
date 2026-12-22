module

public import Packing.MarkLocality
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ENNReal

/-!
## Relocation — Simultaneous transport with source labels in Proposition 3.2

Couplings record positions before and after transport and allow coincident masses to move
separately.
-/
namespace Liu.Fold
open MeasureTheory Oler Finset Metric

structure Relocation (μ ν : Measure Space) where
  joint : Measure (Space × Space)
  before : joint.map Prod.fst = μ
  after : joint.map Prod.snd = ν
  short : ∀ᵐ z ∂joint, dist z.1 z.2 ≤ 2

namespace Relocation

variable {μ ν : Measure Space} (R : Relocation μ ν)

def lift (ξ : Measure Space) := R.joint.withDensity (ξ.rnDeriv μ ∘ Prod.fst)
def push (ξ : Measure Space) := (R.lift ξ).map Prod.snd

variable [SigmaFinite μ]

theorem marginal {ξ : Measure Space} [IsFiniteMeasure ξ] (h : ξ ≤ μ) :
    (R.lift ξ).map Prod.fst = ξ := by
  ext S hs
  rw [lift,Measure.map_apply measurable_fst hs,
    withDensity_apply _ (measurable_fst hs)]
  change (∫⁻ z in Prod.fst ⁻¹' S, ξ.rnDeriv μ z.1 ∂R.joint) = ξ S
  rw [← setLIntegral_map hs (Measure.measurable_rnDeriv ξ μ) measurable_fst,R.before,
    ← withDensity_apply _ hs,Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le h)]

theorem mass {ξ : Measure Space} [IsFiniteMeasure ξ] (h : ξ ≤ μ) :
    R.push ξ Set.univ = ξ Set.univ := by
  have he := congrArg (fun m : Measure Space => m Set.univ) (R.marginal h)
  simpa only [push,Measure.map_apply measurable_fst MeasurableSet.univ, Measure.map_apply measurable_snd MeasurableSet.univ,Set.preimage_univ] using he

theorem finite {ξ : Measure Space} [IsFiniteMeasure ξ] (h : ξ ≤ μ) :
    IsFiniteMeasure (R.push ξ) := ⟨by rw [R.mass h]; exact measure_lt_top _ _⟩

theorem support {ξ : Measure Space} [IsFiniteMeasure ξ] (h : ξ ≤ μ)
    {p : Space} (hs : ξ (ball p 3)ᶜ = 0) :
    ∀ᵐ y ∂R.push ξ, dist p y ≤ 5 := by
  have ha : ∀ᵐ y ∂ξ, y ∈ ball p 3 := by rw [ae_iff]; exact hs
  rw [← R.marginal h] at ha
  have hb : ∀ᵐ z ∂R.lift ξ, dist z.1 z.2 ≤ 2 :=
    (withDensity_absolutelyContinuous R.joint _).ae_le R.short
  apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ha,hb] with z hz hd
  exact (dist_triangle p z.1 z.2).trans (by linarith [mem_ball.mp hz,dist_comm z.1 p])

variable {ι : Type} {I : Finset ι} {ξ : ι → Measure Space} [∀ i, IsFiniteMeasure (ξ i)]

theorem densities (h : (∑ i ∈ I, ξ i) ≤ μ) :
    (fun x => ∑ i ∈ I, (ξ i).rnDeriv μ x) ≤ᵐ[μ] (1 : Space → ℝ≥0∞) := by
  have hm (i : ι) := Measure.measurable_rnDeriv (ξ i) μ
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop)
  intro S hs _
  rw [lintegral_finsetSum _ (fun i _ => hm i),← withDensity_apply _ hs,withDensity_one]
  refine le_trans ?_ (h S)
  rw [_root_.sum_apply]
  apply sum_le_sum
  intro i hi
  have hi' : ξ i ≤ μ := (single_le_sum (f := ξ) (fun _ _ => bot_le) hi).trans h
  rw [← withDensity_apply _ hs,Measure.withDensity_rnDeriv_eq _ _
    (Measure.absolutelyContinuous_of_le hi')]

theorem dominated (h : (∑ i ∈ I, ξ i) ≤ μ) : (∑ i ∈ I, R.push (ξ i)) ≤ ν := by
  have hd : ∀ᵐ x ∂R.joint.map Prod.fst, (∑ i ∈ I, (ξ i).rnDeriv μ x) ≤ 1 := by
    rw [R.before]; exact densities h
  have hh : ∀ᵐ z ∂R.joint, (∑ i ∈ I, (ξ i).rnDeriv μ z.1) ≤ 1 := by
    exact ae_of_ae_map measurable_fst.aemeasurable hd
  have hl : (∑ i ∈ I, R.lift (ξ i)) ≤ R.joint := by
    refine Measure.le_iff.mpr ?_
    intro S hs
    rw [_root_.sum_apply]
    simp only [lift,withDensity_apply _ hs,Function.comp_apply]
    have hm (i : ι) : Measurable (fun z : Space × Space => (ξ i).rnDeriv μ z.1) :=
      (Measure.measurable_rnDeriv (ξ i) μ).comp measurable_fst
    rw [← lintegral_finsetSum I (f := fun i (z : Space × Space) => (ξ i).rnDeriv μ z.1) (fun i _ => hm i)]
    exact (lintegral_mono_ae (ae_restrict_of_ae hh)).trans_eq (by simp)
  unfold push
  rw [← Measure.map_finset_sum measurable_snd.aemeasurable]
  exact (Measure.map_mono hl measurable_snd).trans_eq R.after

end Relocation
end Liu.Fold

/-!
## ChamberMove — Transporting chamber losses to barycenters in Proposition 3.2

Construct all transported measures on the reflected mesh, allowing coincident atoms.
-/
namespace Liu.Fold
open Oler Oler.Local MeasureTheory Real Metric Finset Edge

namespace Relocation

def fixed (μ : Measure Space) : Relocation μ μ where
  joint := μ.map (fun x => (x,x))
  before := by rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
  after := by rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id
  short := by
    apply (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).mpr
    exact Filter.Eventually.of_forall fun _ => by simp

def atom (M : Measure Space) (b : Space) := M Set.univ • Measure.dirac b

def collapse (M : Measure Space) (b : Space) (h : ∀ᵐ x ∂M, dist x b ≤ 2) :
    Relocation M (atom M b) where
  joint := M.map (fun x => (x,b))
  before := by rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
  after := by rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_const M b
  short := (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).mpr h

def combine {μ ν μ' ν' : Measure Space} (a : Relocation μ ν) (b : Relocation μ' ν') :
    Relocation (μ+μ') (ν+ν') where
  joint := a.joint+b.joint
  before := by rw [Measure.map_add _ _ measurable_fst,a.before,b.before]
  after := by rw [Measure.map_add _ _ measurable_snd,a.after,b.after]
  short := ae_add_measure_iff.mpr ⟨a.short,b.short⟩

variable {ι : Type}

def gather (I : Finset ι) (M : ι → Measure Space) (b : ι → Space)
    (h : ∀ i ∈ I, ∀ᵐ x ∂M i, dist x (b i) ≤ 2) :
    Relocation (∑ i ∈ I, M i) (∑ i ∈ I, atom (M i) (b i)) where
  joint := ∑ i ∈ I, (M i).map (fun x => (x,b i))
  before := by
    rw [Measure.map_finset_sum measurable_fst.aemeasurable]
    exact sum_congr rfl fun i hi => (collapse (M i) (b i) (h i hi)).before
  after := by
    rw [Measure.map_finset_sum measurable_snd.aemeasurable]
    exact sum_congr rfl fun i hi => (collapse (M i) (b i) (h i hi)).after
  short := ae_finsetSum_measure_iff.mpr fun i hi => (collapse (M i) (b i) (h i hi)).short

theorem atom_mass (M : Measure Space) (b : Space) : (atom M b).real Set.univ = M.real Set.univ := by
  simp [atom,measureReal_def]

end Relocation
namespace Reflected

theorem moved (a : HalfPacking) (hw : WeightedKissing) {n : ℕ} (m : Mesh a.Y n) (law : m.Laws)
    {ν : Measure Space} (R : Relocation (m.Delta law) ν) :
    ∃ f : Point → Measure Space, (∑ p ∈ a.S, f p) ≤ ν ∧
      ∀ p ∈ a.S, IsFiniteMeasure (f p) ∧ (f p).real Set.univ = (ξ a p).real Set.univ ∧
        charge p.1 ≤ (f p).real Set.univ ∧ ∀ᵐ y ∂f p, dist (loc p) y ≤ 5 := by
  let := m.Delta_local law
  obtain ⟨hd,hh⟩ := simultaneous a hw m law
  refine ⟨fun p => R.push (ξ a p),R.dominated hd,?_⟩
  intro p hp
  have hi : ξ a p ≤ m.Delta law := (single_le_sum (f := ξ a) (fun _ _ => bot_le) hp).trans hd
  have he : (R.push (ξ a p)).real Set.univ = (ξ a p).real Set.univ := by
    rw [measureReal_def,R.mass hi]; rfl
  exact ⟨R.finite hi,he,(hh p hp).1.trans_eq he.symm,R.support hi (hh p hp).2⟩

theorem relocated_all (a : HalfPacking) (hw : WeightedKissing) {n : ℕ}
    (m : Mesh a.Y n) (law : m.Laws) {ι : Type} (I : Finset ι)
    (M : ι → Measure Space) (b : ι → Space) (μ : Measure Space)
    (hd : m.Delta law = μ + ∑ i ∈ I, M i)
    (h : ∀ i ∈ I, ∀ᵐ x ∂M i, dist x (b i) ≤ 2) :
    ∃ f : Point → Measure Space, (∑ p ∈ a.S, f p) ≤
      μ + ∑ i ∈ I, Relocation.atom (M i) (b i) ∧
      ∀ p ∈ a.S, IsFiniteMeasure (f p) ∧ (f p).real Set.univ = (ξ a p).real Set.univ ∧
        charge p.1 ≤ (f p).real Set.univ ∧ ∀ᵐ y ∂f p, dist (loc p) y ≤ 5 := by
  apply moved a hw m law
  rw [hd]
  exact (Relocation.fixed μ).combine (Relocation.gather I M b h)

end Reflected
end Liu.Fold
