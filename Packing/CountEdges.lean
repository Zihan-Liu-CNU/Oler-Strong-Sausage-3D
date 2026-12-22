module

public import Packing.HeavySelection

/-! # Count truncation changes only the graph lower bound and retains all weights -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical RealInnerProductSpace Topology
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Two Graph
open Liu.Checks (Group Verified edges)
variable {X V T : Finset Space} {p : Space} {r s m z a d : ℝ} {k i j n : ℕ}

def Sparse (p : Space) (T : Finset Space) : Prop :=
  5 ≤ T.card → totalDegree p T ≤ 2*(3*(T.card:ℝ)-6)

def Exposed (X : Finset Space) (p : Space) : Prop :=
  ∃ u ∈ unit, projection (neighbours X p) u < 0.065

def Refined (X : Finset Space) (p : Space) : Prop :=
  let k := (weighted X p).card
  (k = 9 ∨ k = 10) → (k:ℝ)-0.6 ≤ 12-kappa X p → Exposed X p →
    totalDegree p (weighted X p) ≤ 2*(3*(k:ℝ)-9)

theorem count_edges (h : Sparse p T) (hl : 2 ≤ T.card) :
    totalDegree p T ≤ 2*(edges T.card 0 : ℝ) := by
  by_cases hh : T.card ≤ 4
  · apply (small_edges p T).trans
    have : T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by omega
    rcases this with ht|ht|ht <;> rw [ht] <;> norm_num [edges]
  rw [edges,ite_eq_right (by simp; omega),Nat.sub_zero,Nat.cast_sub (by omega)]
  push_cast
  exact h (by omega)

theorem truncation (hi : 8 ≤ i) (hk : i ≤ k) (m : ℝ) :
    graphLower i m (edges i 0) ≤ graphLower k m (edges k 0) := by
  have he (q : ℕ) (hq : 8 ≤ q) : graphLower q m (edges q 0) =
      1.07418*q-0.05514*(3*q-6)-0.425*0.26*7*(q-m) := by
    have hq' : (8:ℝ) ≤ q := by exact_mod_cast hq
    rw [graphLower, edges,ite_eq_right (by simp; omega),Nat.sub_zero,Nat.cast_sub (by omega),
      min_eq_right (by linarith)]
    push_cast
    rfl
  rw [he i hi,he k (by omega)]
  linarith only [show (i:ℝ) ≤ k by exact_mod_cast hk]

theorem cert {mode : Checks.Mode} {intr : Bool} (h : Sparse p T)
    (hl : 2 ≤ T.card) (hk : i = T.card ∨ 8 ≤ i ∧ i ≤ T.card)
    (hm : weight p T = m) (v : Verified ⟨mode,i,0,intr⟩ n r m z s) :
    Certificate p T s := by
  refine ⟨v.pos,_,count_edges h hl,?_⟩
  rw [hm]
  apply v.area.trans
  change graphLower i m (edges i 0) ≤ _
  rcases hk with rfl|⟨hh,hh'⟩
  · exact le_rfl
  exact truncation hh hh' m

theorem weighted_size (hp : p ∈ X) : (weighted X p).card+1 ≤ X.card := by
  have h : (weighted X p).card ≤ (X.erase p).card := card_le_card (filter_subset ..)
  rw [card_erase_of_mem hp] at h
  have := card_pos.mpr (show X.Nonempty from ⟨_,hp⟩)
  omega

theorem restrict_weight (ht : T ⊆ weighted X p) : weight p T ≤ 12-kappa X p := by
  rw [← total_weight]
  exact sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => le_max_left ..

theorem two_or_more (h : ¬ Singletons X p V) : 2 ≤ (weighted X p).card := by
  obtain ⟨u,hu,v,hv,he,_⟩ := not_singletons h
  exact one_lt_card.mpr ⟨u,hu,v,hv,he⟩

theorem mode_light {mode : Checks.Mode} (g : Group k j X.card r a d)
    (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (hl : 2 ≤ T.card) (hc : mode = .light ∧ T.card+1 ≤ X.card ∨
      mode = .two ∧ 3 ≤ T.card ∧ T.card+2 ≤ X.card)
    (hm : 12-kappa X p ≤ 7) (he : Sparse p T) :
    ∃ s, Certificate p T s ∧ Verified ⟨mode,min T.card 8,0,false⟩ X.card r (weight p T) 0 s := by
  have h := weight_bounds hx hp ht
  have h' := (restrict_weight ht).trans hm
  have hv : weight p T ≤ ((min T.card 8:ℕ):ℝ) := by
    rw [Nat.cast_min,Nat.cast_ofNat]
    exact le_min h.2 (by linarith)
  obtain ⟨s,hs⟩ := g.low (by omega) (by omega) (mode := mode) (by
    rcases hc with ⟨hm',_⟩|⟨hm',_,_⟩
    · exact .inl ⟨hm',by omega⟩
    exact .inr ⟨hm',by omega,by omega⟩) h.1 h' hv
  exact ⟨s,cert he hl (by omega) rfl hs,hs⟩

end Liu.Link.Layers
