module

public import Packing.RimScale

/-! # Failure of Theorem A forces local counterexamples with arbitrarily small kissing deficits at arbitrarily large scales -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


variable {r₀ s₀ B : ℝ}

/-- Grid site violating the local estimate. The counterexample carries the geometry without any extra rigidity assumption. -/
structure Defect (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
    (w : v.Rim s e) (R η B : ℝ) (j : Grid) : Prop where
  member : j ∈ v.J
  boundary : j ∈ u.J
  flat : 0 ≤ u.ctl.e j ∧ u.ctl.e j < η
  loss : 0 ≤ (v.ledger w R).value j ∧ (v.ledger w R).value j < η
  strict : (v.ledger w R).value j / price R + B * u.ctl.e j < flux v j
  contact : ∀ i ∈ v.G, reach L j i → ∀ a ∈ Y, dist (point j) a ≤ R-5 →
    kappa (reflected v i) a < η
  layer : ∀ i ∈ v.G, reach L j i → ∀ a ∈ Y, dist (point j) a ≤ R →
    (a ∈ sites v ∧ v.depth i a < 0.4) ∨ (a ∉ sites v ∧ 1/2 ≤ v.depth i a)
  mates : ∀ i ∈ v.G, reach L j i → ∀ k ∈ v.G, reach L j k →
    let W := fun m n => paired (reflected v m) (reflected v n) j R (u.ctl.e j)
    (∀ p ∈ reflected v i, dist (point j) p ≤ R-2 → p ∈ W i k) ∧
    (∀ p ∈ reflected v k, dist (point j) p ≤ R-2 → p ∈ W k i) ∧
    ∃ σ : ↥(W i k) ≃ ↥(W k i), ∀ p, dist p.val (σ p).val ≤ 10*u.ctl.e j

theorem defect (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀)
    (h : Roundness r₀ s₀ K) (hy : UnitSet Y) (ha : 3 ≤ 100*L) (ht : 1 ≤ t)
    (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L) (hv : Coherent v)
    (hh : 0 < η) (hR : R ≤ L/20) (hcut : cutoff L R ≤ small R η)
    (hn : ¬ Clean u v (build u v hk hr hrs h hy ha ht) R (small R η) B) :
    ∃ j, Defect u v (build u v hk hr hrs h hy ha ht) R η B j := by
  unfold Clean at hn
  push Not at hn
  obtain ⟨j,hj',hj,hu,hc,hf⟩ := hn
  have he : u.ctl.e j < 0.05 := by linarith only [hu,small_le R η]
  have hl : (v.ledger (build u v hk hr hrs h hy ha ht) R).value j < 1/4 :=
    (hc.trans_le hcut).trans_le ((small_le R η).trans (by norm_num))
  have hR' : R ≤ L/10 := by linarith [v.large]
  refine ⟨j,hj',hj,⟨u.ctl.nn _ hj,hu.trans_le (small_eta _ hh)⟩,
    ⟨(v.ledger _ R).nonneg j,(hc.trans_le hcut).trans_le (small_eta _ hh)⟩,hf,?_,?_,?_⟩
  · intro i hG hi p hp hd
    exact (all_contact u v hk hr hrs h hy ha ht hv hj he hj' hl hR' hi hG hR hp hd).trans_lt
      (small_contact hh (hc.trans_le hcut) hu)
  · intro i hG hi p hp hd
    exact no_switch u v hk hr hrs h hy ha ht hv hj he.le hj' hl hR' hp hd hi hG
  intro i hG hi k hK hk'
  exact matched u v hk hr hrs h hy ha ht hv hj he hj' hl hR' hi hG hk' hK

def Estimate (r₀ s₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K, Body K → Roundness r₀ s₀ K → ∀ t : ℝ, 1 ≤ t →
    (NK K t:ℝ) ≤ √2*Oler.V K*t^3 + Oler.S K/√3*t^2 + C*t

theorem obstruction (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (hn : ¬ Estimate r₀ s₀)
    (R A t₀ : ℝ) (hh : 0 < η) (hb : 0 ≤ B) :
    ∃ (l : ℕ) (hl : 6912 ≤ l), A ≤ l ∧ R ≤ (l:ℝ)/20 ∧
      ∃ (K : Set Space) (hk : Body K) (h : Roundness r₀ s₀ K) (t : ℝ) (ht : 1 ≤ t), t₀ ≤ t ∧
        ∃ (Y : Finset Space) (hy : Fits K t Y) (u : Charts K t (100*l) (coeff r₀ s₀ (100*l))),
          (∃ v : Atlas (dilate K t) Y l, Coherent v) ∧
          ∀ v : Atlas (dilate K t) Y l, Coherent v →
            ∃ j, Defect u v (build u v hk hr hrs h hy.1 (wide hl) ht) R η B j := by
  obtain ⟨l,hl,hA,hR,hcut⟩ := choose_scale R A hh
  have hno : ¬ Matching hr hrs := fun h => hn (linear hr hrs h)
  unfold Matching at hno
  push Not at hno
  obtain ⟨K,hk,h,t,ht,ht₀,Y,hy,u,hf⟩ := hno l t₀ R (small R η) B hl (small_pos R hh) hb
  refine ⟨l,hl,hA,hR,K,hk,h,t,ht,ht₀,Y,hy,u,?_,?_⟩
  · exact coherent hw hs hy.1 (hk.1.image (by fun_prop)) hy.2 u.support
      (show (6912:ℝ) ≤ l by exact_mod_cast hl)
  intro v hv
  exact defect hk hr hrs h hy.1 (wide hl) ht u v hv hh hR hcut (hf v hv)

end Liu.Fold.Rim
