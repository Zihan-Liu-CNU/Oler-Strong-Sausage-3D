module

public import Packing.TwoPayment

/-!
# Light weights in Section 11

Connecting and sampling preserve the definition of Q.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}

open scoped Topology
open Filter Graph
variable {z : ℝ}

/-- For two components retain the Section 10 inequality and the scalar comparison for k ≥ 3. -/
structure MultiInputs (X : Finset Space) (p : Space) (r : ℝ) : Prop where
  one : ∀ V, Bridged X p V → ¬ Singletons X p V → (pieces V (π/4)).card = 1 →
    B.p X.card ≤ Q X r p V
  two : ∀ V, Bridged X p V → ¬ Singletons X p V → (pieces V (π/4)).card = 2 →
    Two.FluxBound X p V r ∧
    ∀ S ∈ pieces V (π/4), 3 ≤ (Two.block X p V S).card → (Two.block X p V S).card+2 ≤ X.card →
      B.p X.card ≤ Two.cost X p V r S + Two.penalty r

theorem persists {U : Finset Space} (hv : Directions X p V) (hs : ¬ Singletons X p V) (h : V ⊆ U) :
    ¬ Singletons X p U := by
  obtain ⟨q,hq,w,hw,hn,he⟩ := not_singletons hs
  have h₁ := part_disk (hv.1 (weighted_true hq)) (ray_unit hq) Two.qi
    (disk_center (ray_unit hq) _)
  have h₂ := h₁
  rw [he] at h₂
  exact fun H => hn (H hq hw (part_eq_of_mem (ArcTube.part_mono h _ _ h₁)
    (ArcTube.part_mono h _ _ h₂)))

theorem MultiInputs.pay (M : MultiInputs X p r) (hx : UnitSet X) (hp : p ∈ X)
    (hn : 4 ≤ X.card) (hr : B.Threshold X.card r) (hz : z ≤ B.p X.card)
    (V : Finset Space) (D : Bridged X p V) (hs : ¬ Singletons X p V) :
    AngularPayment X r p z := by
  left
  intro ε hε
  have hc : Continuous (fun c => 2*Two.loss r c) := by unfold Two.loss; fun_prop
  have hh : ∀ᶠ c in 𝓝[<] R, 2*Two.loss r c < ε :=
    (hc.continuousWithinAt (x := R) (s := Set.Iio R)).eventually_lt_const (by
      simpa [Two.loss] using hε)
  obtain ⟨c,hc',hc⟩ := (hh.and (show ∀ᶠ c in 𝓝[<] R, c ∈ Set.Ioo 0 R from
    Ioo_mem_nhdsLT (by linarith [rRange.1]))).exists
  obtain ⟨U,hu,du,ht⟩ := ArcTube.pair_areas hx hp D hc.1.le hc.2
  have hs' := persists D.dirs hs hu
  have hl := du.at_most_two hx hp
  obtain ⟨S,hS,_⟩ := Two.large_block du.dirs hs'
  have hm := card_pos.mpr (show (pieces U (π/4)).Nonempty from ⟨S,hS⟩)
  refine ⟨U,du.dirs,hz.trans ?_⟩
  by_cases he : (pieces U (π/4)).card = 1
  · exact (M.one U du hs' he).trans (le_add_of_nonneg_right hε.le)
  have he' : (pieces U (π/4)).card = 2 := by omega
  obtain ⟨hf,hg⟩ := M.two U du hs' he'
  exact (Two.paid hx hp hn hr du hs' he' hc.2 ht hf hg).trans (add_le_add le_rfl hc'.le)

end Liu.Link.Flux
