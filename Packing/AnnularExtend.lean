module

public import Verified.Bank
public import Packing.RadialCover

/-!
## AnnularSum — Spherical Voronoi sums at equality

Adapted from Defs and Assembly in Kepler.Text.Packing.CountSpheres. The upstream solid angle
estimates and numerical certificates apply here.
-/
/-
MIT License

Copyright (c) 2026 Zhang Zhuo

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Liu.Fold.Align.Annular
open Kepler Kepler.Text Kepler.Geom Kepler.Text.CountSpheres Set Classical MeasureTheory

theorem count_sum {V : Finset V3} (k : V3 → ℕ) (hpa : packIneqDefAP22)
    (_hn : 12 < V.card)
    (hik : ∀ v ∈ V, 3 ≤ k v ∧ 1 ≤ ‖v‖ / 2 ∧ ‖v‖ / 2 ≤ h0)
    (hksum : ∑ v ∈ V, (k v : ℝ) ≤ ((6 * V.card - 12 : ℕ) : ℝ))
    (hasum : ∑ v ∈ V, max 0 (regularSphericalPolygonAreaP22
        (‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi)
    (hlsum : 12 ≤ ∑ v ∈ V, lfun (‖v‖ / 2)) : V.card < 16 := by
  by_contra hge
  have hn16 : (16 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (show 16 ≤ V.card by omega)
  have hsumle : ∑ v ∈ V, (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2)) ≤ 4 * Real.pi :=
    le_trans (Finset.sum_le_sum fun v hv =>
      cs_BIEFJHU_explicit (‖v‖ / 2) (k v) hpa ⟨(hik v hv).2.1, (hik v hv).2.2⟩ (hik v hv).1) hasum
  have hsplit : ∑ v ∈ V, (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2)) =
      0.591 * (V.card : ℝ) - 0.0331 * (∑ v ∈ V, (k v : ℝ)) +
        0.506 * (∑ v ∈ V, lfun (‖v‖ / 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have hka : ∑ v ∈ V, (k v : ℝ) ≤ 6 * (V.card : ℝ) - 12 := by
    have h12 : 12 ≤ 6 * V.card := by omega
    rwa [Nat.cast_sub h12, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hksum
  have hpi : (4 : ℝ) * Real.pi < 12.5664 := by linarith [Real.pi_lt_d4]
  linarith

theorem isolation_sum {V : Finset V3} (k : V3 → ℕ) (v0 : V3) (hpa : packIneqDefAP22)
    (hv0 : v0 ∈ V) (hn : 12 < V.card) (hv0n : ‖v0‖ = 2)
    (hik : ∀ v ∈ V, 3 ≤ k v ∧ 1 ≤ ‖v‖ / 2 ∧ ‖v‖ / 2 ≤ h0)
    (hksum : ∑ v ∈ V, (k v : ℝ) ≤ ((6 * V.card - 12 : ℕ) : ℝ))
    (hasum : ∑ v ∈ V, max 0 (regularSphericalPolygonAreaP22
        (if v = v0 then Real.cos 0.797
          else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi)
    (hlsum : 12 ≤ ∑ v ∈ V, lfun (‖v‖ / 2)) : False := by
  have hn13 : (13 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (show 13 ≤ V.card by omega)
  have hterm : ∀ v ∈ V, (if v = v0 then (1 : ℝ) else 0) +
      (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2)) ≤
      max 0 (regularSphericalPolygonAreaP22
        (if v = v0 then Real.cos 0.797
          else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) := by
    intro v hv
    by_cases hvv0 : v = v0
    · simp only [ite_eq_left hvv0]
      have h1 : ‖v‖ / 2 = 1 := by rw [hvv0, hv0n]; norm_num
      rw [h1]; linarith [cs_UKBRPFE_explicit (k v) hpa (hik v hv).1]
    · simp only [ite_eq_right hvv0, zero_add]
      exact cs_BIEFJHU_explicit (‖v‖ / 2) (k v) hpa ⟨(hik v hv).2.1, (hik v hv).2.2⟩ (hik v hv).1
  have hsumle := le_trans (Finset.sum_le_sum hterm) hasum
  have hsplit : ∑ v ∈ V, ((if v = v0 then (1 : ℝ) else 0) +
      (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2))) =
      1 + 0.591 * (V.card : ℝ) - 0.0331 * (∑ v ∈ V, (k v : ℝ)) +
        0.506 * (∑ v ∈ V, lfun (‖v‖ / 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' V v0 (fun _ => (1 : ℝ)), ite_eq_left hv0,
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have hka : ∑ v ∈ V, (k v : ℝ) ≤ 6 * (V.card : ℝ) - 12 := by
    have h12 : 12 ≤ 6 * V.card := by omega
    rwa [Nat.cast_sub h12, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hksum
  have hpi : (4 : ℝ) * Real.pi < 12.5664 := by linarith [Real.pi_lt_d4]
  linarith


private theorem cs_card_packing_ball (r : ℝ) (hr : 0 ≤ r) :
    ∃ n : ℕ, ∀ S : Set V3, Packing S → S ⊆ Metric.ball 0 r → S.Finite ∧ S.ncard ≤ n := by
  refine ⟨Nat.ceil ((r + 1) ^ 3), fun S hP hsub => ?_⟩
  have hfin : S.Finite := (hP.finite_inter_ball r).subset fun v hv => ⟨hv, hsub hv⟩
  refine ⟨hfin, ?_⟩
  obtain ⟨T, hT⟩ := hfin.exists_finset_coe
  have hdisj : (T : Set V3).PairwiseDisjoint (fun v => Metric.ball v 1) := by
    intro u hu v hv hne
    have hdist := hP.dist_ge_two (hT ▸ hu) (hT ▸ hv) hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨w, hwu, hwv⟩ := Set.ne_empty_iff_nonempty.mp hne'
    rw [Metric.mem_ball] at hwu hwv
    linarith [dist_triangle u w v, dist_comm u w]
  have hsubB : (⋃ v ∈ T, Metric.ball v 1) ⊆ Metric.ball 0 (r + 1) := by
    intro w hw; simp only [mem_iUnion, exists_prop] at hw
    obtain ⟨v, hvT, hwv⟩ := hw
    have hvr := Metric.mem_ball.mp (hsub (by rw [← hT]; exact hvT))
    rw [Metric.mem_ball] at hwv ⊢; linarith [dist_triangle w v 0]
  have hle := MeasureTheory.measure_mono hsubB (μ := MeasureTheory.volume)
  rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hle
  simp only [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    Finset.sum_const, nsmul_eq_mul] at hle
  rw [← ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ r + 1), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hcard : (T.card : ℝ) ≤ (r + 1) ^ 3 := by nlinarith [Real.pi_pos]
  rw [← hT, Set.ncard_coe_finset]
  exact_mod_cast le_trans hcard (Nat.le_ceil _)

def Tight (W : Set V3) :=
  13 ≤ W.ncard ∧ ∀ hf : W.Finite, 12 ≤ ∑ v ∈ hf.toFinset, lfun (‖v‖/2)

theorem complete (W S : Set V3) (r : ℝ) (hP : Packing W)
    (hW : W ⊆ ballAnnulus) (hloc : Tight W) (hSW : S ⊆ W)
    (hr : 2 ≤ r ∧ r ≤ 2 * h0)
    (hsep : ∀ v w : V3, v ∈ S → w ∈ W → dist v w < r → v = w) :
    ∃ V : Set V3, V ⊆ ballAnnulus ∧ Packing V ∧ weaklySaturatedP22 V r (2 * h0) ∧
      V.Finite ∧ W ⊆ V ∧ (∀ v w : V3, v ∈ S → w ∈ V → dist v w < r → v = w) ∧
      Tight V ∧ 13 ≤ V.ncard := by
  obtain ⟨n, hn⟩ := cs_card_packing_ball (2 * h0 + 1) (by norm_num [h0])
  let WW : Set (Set V3) :=
    {V | W ⊆ V ∧ Packing V ∧ V ⊆ ballAnnulus ∧
      ∀ v w : V3, v ∈ S → w ∈ V → dist v w < r → v = w}
  have hWmem : W ∈ WW := ⟨Subset.rfl, hP, hW, hsep⟩
  have hbound : ∀ V ∈ WW, V.Finite ∧ V.ncard ≤ n := fun V hV =>
    hn V hV.2.1 fun v hv =>
      Metric.closedBall_subset_ball (by linarith) (Metric.mem_closedBall.mpr (hV.2.2.1 hv).1)
  have hImgFin : (Set.ncard '' WW).Finite :=
    (Set.finite_Iic n).subset fun _ ⟨V, hV, h⟩ => h ▸ (hbound V hV).2
  obtain ⟨a, ⟨x, hxWW, hxa⟩, hamax⟩ :=
    Set.exists_max_image (Set.ncard '' WW) id hImgFin ⟨W.ncard, W, hWmem, rfl⟩
  obtain ⟨hWx, hxP, hxann, hxsep⟩ := hxWW
  have hxfin : x.Finite := (hbound x ⟨hWx, hxP, hxann, hxsep⟩).1
  have hws : weaklySaturatedP22 x r (2 * h0) := by
    intro v hv2 hvc
    by_contra hcon
    have hno : ∀ u ∈ x, ¬ dist u v < r := fun u hu hlt =>
      hcon ⟨u, hu, ((ckq_in_ball_annulus u).mp (hxann hu)).2.2, hlt⟩
    have hvx : v ∉ x := fun hv =>
      hcon ⟨v, hv, fun h => by rw [h, dist_self] at hv2; norm_num at hv2,
        by rw [dist_self]; linarith [hr.1]⟩
    have hvann : v ∈ ballAnnulus := (ckq_in_ball_annulus v).mpr
      ⟨by simpa only [dist_zero_left] using hv2,
       by simpa only [dist_zero_left] using hvc,
       fun h => by rw [h, dist_self] at hv2; norm_num at hv2⟩
    have hyP : Packing (insert v x) := fun u hu w hw hd => by
      rcases hu with rfl | hux <;> rcases hw with rfl | hwx
      · rfl
      · exact absurd (by rw [dist_comm]; linarith [hr.1]) (hno w hwx)
      · exact absurd (by linarith [hr.1]) (hno u hux)
      · exact hxP u hux w hwx hd
    have hyWW : insert v x ∈ WW := ⟨hWx.trans (Set.subset_insert _ _), hyP,
      Set.insert_subset hvann hxann, fun p q hp hq hd => by
        rcases hq with rfl | hqx
        · exact absurd hd (hno p (hWx (hSW hp)))
        · exact hxsep p q hp hqx hd⟩
    have hcard : (insert v x).ncard ≤ a := hamax _ ⟨insert v x, hyWW, rfl⟩
    rw [Set.ncard_insert_of_notMem hvx hxfin, hxa] at hcard; omega

  have hc := hloc.1.trans (Set.ncard_le_ncard hWx hxfin)
  refine ⟨x,hxann,hxP,hws,hxfin,hWx,hxsep,⟨hc,?_⟩,hc⟩
  intro hf
  have hfW := fat_lemma1 W hP hW
  apply (hloc.2 hfW).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ hp => hf.mem_toFinset.mpr (hWx (hfW.mem_toFinset.mp hp))
  intro v hv _
  have hh := (ckq_in_ball_annulus v).mp (hxann (hf.mem_toFinset.mp hv))
  exact div_nonneg (sub_nonneg.mpr (by linarith [hh.2.1])) (by norm_num [h0])

end Liu.Fold.Align.Annular
end
end

/-!
## AnnularCount — Saturated extension and strict margins at total weight twelve

Adapted from Defs and Assembly in Kepler.Text.Packing.CountSpheres.
-/
/-
MIT License

Copyright (c) 2026 Zhang Zhuo

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Liu.Fold.Align.Annular
open Kepler Kepler.Text Kepler.Geom Kepler.Text.CountSpheres Set Classical MeasureTheory

theorem count (V : Set V3) (hP : Packing V) (hpa : packIneqDefAP22)
    (hV : V ⊆ ballAnnulus) (hloc : Tight V) :
    V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15 := by
  classical
  have hfin : V.Finite := fat_lemma1 V hP hV
  have h13 : 13 ≤ V.ncard := hloc.1
  obtain ⟨V', hV'a, hV'p, hV'ws, hV'fin, hWV, -, hV'loc, hV'13⟩ :=
    complete V ∅ 2 hP hV hloc (Set.empty_subset _)
      ⟨le_refl 2, show (2 : ℝ) ≤ 2 * h0 from by norm_num [h0]⟩
      fun a _ ha _ _ => absurd ha (Set.notMem_empty a)
  let Vfin : Finset V3 := hV'fin.toFinset
  have hVfin_coe : (Vfin : Set V3) = V' := hV'fin.coe_toFinset
  have hcard13 : 13 ≤ Vfin.card := by
    rwa [← Set.ncard_eq_toFinset_card V' hV'fin]
  let θ : V3 → ℝ := fun v => acs (‖v‖ / 4) - Real.pi / 6
  let C : CapConfig :=
    { V := Vfin
      theta := θ
      r := 2
      hV := by rwa [hVfin_coe]
      hP := by rwa [hVfin_coe]
      hws := by rwa [hVfin_coe]
      hr := ⟨le_refl 2, by norm_num [h0]⟩
      hcard := hcard13
      htheta := fun v hv w hw hvw => by
        have hv' : v ∈ V' := hV'fin.mem_toFinset.mp hv
        have hw' : w ∈ V' := hV'fin.mem_toFinset.mp hw
        exact cs_YSSKQOY_VECTOR v w (hV'a hv') (hV'a hw')
          (le_of_not_gt fun h => hvw (hV'p v hv' w hw' h))
      htpos := fun v hv => cs_THETA_BOUNDS v (hV'a (hV'fin.mem_toFinset.mp hv)) }
  obtain ⟨k, hk3, hksum, hasum⟩ := C.exists_spherical_voronoi_counts
  have hcos_eq : ∀ v ∈ Vfin,
      Real.cos (θ v) = ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2 := by
    intro v hv
    have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
    have h1 := cs_cosg (‖v‖ / 2) ⟨by linarith [hvn.1], by linarith [hvn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]⟩
    simpa only [θ, show ‖v‖ / 2 / 2 = ‖v‖ / 4 by ring] using h1
  have hasum' : ∑ v ∈ Vfin, max 0 (regularSphericalPolygonAreaP22
      (‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi := by
    refine le_trans (le_of_eq ?_) hasum
    exact Finset.sum_congr rfl fun v hv => by rw [hcos_eq v hv]
  have hksum' : ∑ v ∈ Vfin, (k v : ℝ) ≤ ((6 * Vfin.card - 12 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hksum
  have hn16 : Vfin.card < 16 :=
    count_sum k hpa (by omega)
      (fun v hv => by
        have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
        exact ⟨hk3 v hv, by linarith [hvn.1], by linarith [hvn.2.1]⟩)
      hksum' hasum' (hV'loc.2 hV'fin)
  have hV'16 : V'.ncard < 16 := by rwa [Set.ncard_eq_toFinset_card V' hV'fin]
  have hV16 : V.ncard < 16 := lt_of_le_of_lt (Set.ncard_le_ncard hWV hV'fin) hV'16
  omega

/-- HOL `XULJEPR` (`counting_spheres.hl:7191`) — direct spherical Voronoi proof. -/
theorem no_isolated (V : Set V3) (hP : Packing V) (hV : V ⊆ ballAnnulus)
    (hpa : packIneqDefAP22)
    (hv : ∃ v ∈ V, ‖v‖ = 2 ∧ ∀ u ∈ V, u ≠ v → 2 * h0 ≤ dist u v) :
    ¬ Tight V := by
  classical
  intro hloc
  obtain ⟨v0, hv0V, hv0n, hfar⟩ := hv
  obtain ⟨V', hV'a, hV'p, hV'ws, hV'fin, hWV, hV'sep, hV'loc, hV'13⟩ :=
    complete V {v0} (2 * h0) hP hV hloc
      (fun a ha => by rw [Set.mem_singleton_iff.mp ha]; exact hv0V)
      ⟨show (2 : ℝ) ≤ 2 * h0 from by norm_num [h0], le_refl _⟩
      (by
        intro a w ha hw hlt
        have ha0 : a = v0 := Set.mem_singleton_iff.mp ha
        subst ha0; by_contra hne
        have hle : 2 * h0 ≤ dist w a := hfar w hw fun he => hne he.symm
        rw [dist_comm a w] at hlt; linarith)
  have hfarV' : ∀ w ∈ V', w ≠ v0 → 2 * h0 ≤ dist w v0 := by
    intro w hw' hne; by_contra hlt
    exact hne (hV'sep v0 w (Set.mem_singleton v0) hw'
      (show dist v0 w < 2 * h0 from by rw [dist_comm]; exact not_le.mp hlt)).symm
  let Vfin : Finset V3 := hV'fin.toFinset
  have hVfin_coe : (Vfin : Set V3) = V' := hV'fin.coe_toFinset
  have hcard13 : 13 ≤ Vfin.card := by rwa [← Set.ncard_eq_toFinset_card V' hV'fin]
  let θ : V3 → ℝ := fun z => if z = v0 then (0.797 : ℝ) else acs (‖z‖ / 4) - Real.pi / 6
  let C : CapConfig :=
    { V := Vfin
      theta := θ
      r := 2 * h0
      hV := by rwa [hVfin_coe]
      hP := by rwa [hVfin_coe]
      hws := by rwa [hVfin_coe]
      hr := ⟨by norm_num [h0], le_refl _⟩
      hcard := hcard13
      htheta := fun v hv w hw hvw =>
        cs_YSSKQOY_VECTOR2_ALT V' v w v0 hV'a hV'p
          (hV'fin.mem_toFinset.mp hv) (hV'fin.mem_toFinset.mp hw) hvw hfarV' hpa hv0n
      htpos := fun v hv => by
        dsimp only [θ]
        by_cases hvv0 : v = v0
        · rw [ite_eq_left hvv0]; exact ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        · rw [ite_eq_right hvv0]; exact cs_THETA_BOUNDS v (hV'a (hV'fin.mem_toFinset.mp hv)) }
  obtain ⟨k, hk3, hksum, hasum⟩ := C.exists_spherical_voronoi_counts
  have hcos_eq : ∀ v ∈ Vfin, Real.cos (θ v) =
      if v = v0 then Real.cos 0.797
      else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2 := by
    intro v hv
    dsimp only [θ]
    by_cases hvv0 : v = v0
    · simp only [ite_eq_left hvv0]
    · simp only [ite_eq_right hvv0]
      have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
      have h1 := cs_cosg (‖v‖ / 2) ⟨by linarith [hvn.1], by linarith [hvn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]⟩
      simpa only [show ‖v‖ / 2 / 2 = ‖v‖ / 4 by ring] using h1
  have hasum' : ∑ v ∈ Vfin, max 0 (regularSphericalPolygonAreaP22
      (if v = v0 then Real.cos 0.797
        else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi := by
    refine le_trans (le_of_eq ?_) hasum
    exact Finset.sum_congr rfl fun v hv => by rw [hcos_eq v hv]
  have hksum' : ∑ v ∈ Vfin, (k v : ℝ) ≤ ((6 * Vfin.card - 12 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hksum
  exact isolation_sum (V := Vfin) k v0 hpa (hV'fin.mem_toFinset.mpr (hWV hv0V))
    (show 12 < Vfin.card by omega) hv0n
    (fun v hv => by
      have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
      exact ⟨hk3 v hv, by linarith [hvn.1], by linarith [hvn.2.1]⟩)
    hksum' hasum' (hV'loc.2 hV'fin)

end Liu.Fold.Align.Annular
end
end

/-! ## AnnularEquality — At most fifteen sites on an equality shell and no isolated contacts on crowded shells -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

open Oler.KeplerLink

def localScale (p q : Space) := Oler.KeplerLink.twice (q-p)

theorem localScale_inj (p : Space) : Function.Injective (localScale p) :=
  fun _ _ h => sub_left_inj.mp (Oler.KeplerLink.twice_inj h)

theorem localScale_dist (p q a : Space) :
    dist (localScale p q) (localScale p a) = 2*dist q a := by
  rw [dist_eq_norm,localScale,localScale,Oler.KeplerLink.twice,Oler.KeplerLink.twice,← smul_sub,
    sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by norm_num),dist_eq_norm]

def LinkedShell (X : Finset Space) (p : Space) :=
  ∀ q ∈ shell X p, ‖p-q‖ = 1 → ∃ a ∈ shell X p, a ≠ q ∧ ‖a-q‖ < 63/50

theorem shell_restriction (hx : UnitSet X) (hp : p ∈ X) (h : kappa X p = 0)
    (hc : 13 ≤ (shell X p).card) :
    ((shell X p).card = 13 ∨ (shell X p).card = 14 ∨ (shell X p).card = 15) ∧ LinkedShell X p := by
  let S := shell X p
  let A := S.image (fun q => q-p)
  let V := S.image (localScale p)
  have he : V = A.image Oler.KeplerLink.twice := by unfold A;rw [image_image];rfl
  have hu : UnitSet A := by
    intro a ha b hb hn
    obtain ⟨x,hx',rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hb
    rw [sub_sub_sub_cancel_right]
    exact hx (mem_of_mem_erase (mem_filter.mp hx').1) (mem_of_mem_erase (mem_filter.mp hy').1)
      (fun hh => hn (by rw [hh]))
  have hs : Rays.shell A 0 := by
    intro a ha
    obtain ⟨x,hx',rfl⟩ := mem_image.mp ha
    rw [sub_zero,norm_sub_rev]
    exact ⟨shell_sep hx hp hx',(mem_filter.mp hx').2.le⟩
  have hP : Kepler.Packing (V : Set Space) := by rw [he];exact scaled_packing hu
  have hV : (V : Set Space) ⊆ Kepler.Text.ballAnnulus := by rw [he];exact scaled_shell hs
  have hn : (V : Set Space).ncard = S.card := by
    rw [Set.ncard_coe_finset,card_image_of_injective _ (localScale_inj p)]
  have ht : Annular.Tight (V : Set Space) := by
    refine ⟨hc.trans_eq hn.symm,?_⟩
    intro hf
    rw [show hf.toFinset = V from Finset.finite_toSet_toFinset V]
    rw [show V = S.image (localScale p) from rfl,sum_image (localScale_inj p).injOn]
    refine (shell_sum h).symm.le.trans (sum_le_sum fun q hq => ?_)
    have hh : ‖q-p‖ ≤ Kepler.Text.h0 := by rw [cutoff,norm_sub_rev];exact (mem_filter.mp hq).2.le
    rw [localScale,Oler.KeplerLink.twice_norm,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      ← Kepler.Text.cs_lmfun_eq_lfun hh,weight_eq,value,norm_sub_rev]
  constructor
  · have ha := Annular.count _ hP bank hV ht
    rwa [hn] at ha
  intro q hq hq'
  by_contra hno
  apply Annular.no_isolated _ hP hV bank _ ht
  refine ⟨_,mem_image_of_mem (localScale p) hq,?_,?_⟩
  · rw [localScale,Oler.KeplerLink.twice_norm,norm_sub_rev,hq',mul_one]
  intro a ha hne
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
  have hle : 63/50 ≤ ‖w-q‖ := le_of_not_gt (fun hn =>
    hno ⟨w,hw,fun he => hne (congrArg (localScale p) he),hn⟩)
  rw [localScale_dist,cutoff,dist_eq_norm]
  linarith

end Liu.Fold.Align
end
end

/-! ## AnnularProfile — First- and second-order blocking at noncontacts and the contact deficit identity -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

theorem shell_length (h : kappa X p = 0) :
    ∑ q ∈ shell X p, (‖p-q‖-1) = (13/50)*(((shell X p).card:ℝ)-12) := by
  have hs (q) (hq : q ∈ shell X p) : ‖p-q‖ - 1 = (13/50)*(1-value p q) := by
    have ht : ‖p-q‖ < 63/50 := (mem_filter.mp hq).2
    rw [value,kiss,max_eq_right (by linarith : (0:ℝ) ≤ (63/50-‖p-q‖)/(13/50))]
    ring
  rw [sum_congr rfl hs,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,shell_sum h]

def BlockedPoint (X : Finset Space) (p q : Space) :=
  3 ≤ (touches X p q).card ∧ ∀ d : Space, ‖d‖ = 1 → ⟪q-p,d⟫ ≤ 0 →
    ∃ a ∈ touches X p q, ⟪q-a,d⟫ < 0

def ShellData (X : Finset Space) (p : Space) :=
  let S := shell X p
  (∑ q ∈ S, (‖p-q‖-1) = (13/50)*((S.card:ℝ)-12)) ∧
    ((S.card = 12 ∧ ∀ q ∈ S, ‖p-q‖ = 1) ∨
     ((S.card = 13 ∨ S.card = 14 ∨ S.card = 15) ∧ LinkedShell X p ∧
      ∀ q ∈ S, 1 < ‖p-q‖ → BlockedPoint X p q))

theorem finite_shells (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X)
    (h : kappa X p = 0) : ShellData X p := by
  refine ⟨shell_length h,?_⟩
  rcases (shell_size hx hp h).eq_or_lt with hc|hc
  · exact .inl ⟨hc.symm,fun q hq => unit_shell hx hp h hc.ge hq⟩
  obtain ⟨ha,hb⟩ := shell_restriction hx hp h hc
  refine .inr ⟨ha,hb,fun q hq hh => ⟨three hw hx hp h hq hh,?_⟩⟩
  intro d hd hn
  have ht : ∃ a ∈ shell X p, ‖q-a‖ = 1 ∧ ⟪q-a,d⟫ < 0 := by
    rcases hn.lt_or_eq with h'|h'
    · exact blocked hw hx hp h hq hh d h'
    exact tangent_block hw hx hp h hq hh d hd h'
  obtain ⟨a,ha,he,hlt⟩ := ht
  exact ⟨a,mem_filter.mpr ⟨ha,he⟩,hlt⟩

def Profiles (r : ℝ) (u : Fin N → Space) :=
  ∀ p ∈ cloud u, ‖p‖ < r → ShellData (cloud u) p

theorem Exact.profiles (h : Exact r u) (hw : WeightedKissing) : Profiles r u :=
  fun _ hp hd => finite_shells hw h.unit hp (h.tight hp hd)

def ProfileCriterion : Prop :=
  ∃ r : ℝ, 55 ≤ r ∧ ∀ N ≤ Mesh.siteCap (r+4), ∀ u : Fin N → Space,
    Exact r u → Covered r u → Profiles r u → (Twelve r u ∨ Crowded r u) → regularCover u

theorem from_profiles {r₀ s₀ : ℝ} (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (h : ProfileCriterion) : Rim.Estimate r₀ s₀ := by
  obtain ⟨r,h₁,H⟩ := h
  exact from_regular hw hs hr hrs ⟨r,h₁,fun N hN u hu hc => H N hN u hu hc (hu.profiles hw)⟩

end Liu.Fold.Align
end
end

/-! ## AnnularFive — Exact exclusion of five angular gaps about an axis -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}


theorem contact_angles :
    1/3 < cos (3*π/8) ∧ cos (2*π/5) < 1/3 := by
  constructor
  · rw [show 3*π/8 = π/2-π/8 by ring,cos_pi_div_two_sub,sin_pi_div_eight]
    have h : √(2:ℝ) < 1.5 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num
    have ht : (2:ℝ)/3 < √(2-√2) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith
  rw [show 2*π/5 = 2*(π/5) by ring,cos_two_mul,cos_pi_div_five]
  have h : √(5:ℝ) < 2.3 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem no_five_gaps (g : Fin 5 → ℝ) (hs : ∑ i, g i = 2*π) (hn : ∀ i, 0 ≤ g i)
    (hd : ∀ i, cos (g i) = 1/3 ∨ cos (g i) ≤ 0) : False := by
  have hf (i) : 3*π/8 < g i := by
    by_contra! h
    have he := Real.strictAntiOn_cos.antitoneOn
      (show g i ∈ Set.Icc (0:ℝ) π from ⟨hn i,by linarith [pi_pos]⟩)
      (show 3*π/8 ∈ Set.Icc (0:ℝ) π from ⟨by positivity,by linarith [pi_pos]⟩) h
    rcases hd i with hh|hh <;> linarith [contact_angles.1]
  have hu (i) : g i < π/2 := by
    let F := (univ : Finset (Fin 5)).erase i
    have hm : ∑ _j ∈ F, 3*π/8 < ∑ j ∈ F, g j :=
      sum_lt_sum_of_nonempty (card_pos.mp (by simp [F])) (fun j _ => hf j)
    rw [sum_const,nsmul_eq_mul,show F.card = 4 by simp [F]] at hm
    norm_num at hm
    have he : g i + ∑ j ∈ F, g j = 2*π := (add_sum_erase _ _ (mem_univ i)).trans hs
    linarith
  have ht (i) : g i < 2*π/5 := by
    have ha : g i ∈ Set.Icc (0:ℝ) π := ⟨hn i,by linarith [hu i,pi_pos]⟩
    have hp := Real.strictAntiOn_cos ha (show π/2 ∈ Set.Icc (0:ℝ) π from
      ⟨by positivity,by linarith [pi_pos]⟩) (hu i)
    rw [cos_pi_div_two] at hp
    have he := (hd i).resolve_right hp.not_ge
    by_contra! h
    have hh := Real.strictAntiOn_cos.antitoneOn
      (show 2*π/5 ∈ Set.Icc (0:ℝ) π from ⟨by positivity,by linarith [pi_pos]⟩) ha h
    linarith [contact_angles.2]
  have hsum : ∑ i, g i < ∑ _i : Fin 5, 2*π/5 :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ht i)
  rw [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

theorem circular_gap (S : Finset Space) (θ : Space → ℝ)
    (hb : ∀ p, -π ≤ θ p ∧ θ p ≤ π)
    (hd : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      cos (θ p-θ q) = 1/3 ∨ cos (θ p-θ q) ≤ 0) : S.card ≤ 4 := by
  by_contra! hn
  obtain ⟨T,_,hs,hT⟩ := exists_subsuperset_card_eq (empty_subset S) (by simp : (∅ : Finset Space).card ≤ 5) hn
  let e := (T.equivFinOfCardEq hT).symm
  let r := finRotate 5
  let ix := (Tuple.sort (fun i => θ (e i))).trans e
  let a := fun i => θ (ix i)
  let g := fun i => a (r i) - a i + if i = Fin.last 4 then 2*π else 0
  have hm : Monotone a := Tuple.monotone_sort (fun i => θ (e i))
  apply no_five_gaps g
  · unfold g
    rw [sum_add_distrib,sum_sub_distrib,Equiv.sum_comp r a,sub_self,zero_add]
    simp
  · intro i
    unfold g
    split
    · linarith [(hb (ix (r i))).1,(hb (ix i)).2,show a (r i) = θ (ix (r i)) from rfl,
        show a i = θ (ix i) from rfl]
    next hi =>
      rw [add_zero]
      exact sub_nonneg.mpr (hm ((lt_finRotate_iff_ne_last i).mpr hi).le)
  intro i
  have hne : r i ≠ i := by
    by_cases hi : i = Fin.last 4
    · subst i
      decide
    exact ((lt_finRotate_iff_ne_last i).mpr hi).ne'
  have hh := hd _ (hs (ix (r i)).property) _ (hs (ix i).property)
    (fun he => hne (ix.injective (Subtype.ext he)))
  have he : cos (g i) = cos (a (r i)-a i) := by unfold g;split <;> simp [cos_add_two_pi]
  rw [he]
  exact hh

end Liu.Fold.Align
end
end

/-! ## AnnularContacts — At most four common contacts per contact edge on a twelve-site shell -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

def shared (X : Finset Space) (p q : Space) :=
  X.filter fun a => ‖p-a‖ = 1 ∧ ‖q-a‖ = 1

theorem common_four (hpq : ‖p-q‖ = 1)
    (hd : ∀ a ∈ shared X p q, ∀ b ∈ shared X p q, a ≠ b →
      ‖a-b‖ = 1 ∨ 63/50 ≤ ‖a-b‖) : (shared X p q).card ≤ 4 := by
  obtain ⟨f,hf,hl,hr⟩ := Link.Lens.axis p q
  rw [hpq] at hl hr
  have hc (a) (ha : a ∈ shared X p q) : (f a).1 = 0 ∧ ‖(f a).2‖^2 = 3/4 := by
    have h₁ := hf p a
    have h₂ := hf q a
    rw [hl,(mem_filter.mp ha).2.1] at h₁
    rw [hr,(mem_filter.mp ha).2.2] at h₂
    simp only [d2,zero_sub,norm_neg] at h₁ h₂
    have he : (f a).1 = 0 := by linarith
    rw [he] at h₁
    exact ⟨he,by linarith⟩
  apply circular_gap _ (fun a => (Link.Lens.z (f a)).arg)
    (fun a => ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩)
  intro a ha b hb hn
  obtain ⟨ha₀,ha₁⟩ := hc a ha
  obtain ⟨hb₀,hb₁⟩ := hc b hb
  have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ha₁.trans hb₁.symm)
  have ht := hf a b
  rw [Link.Lens.polar,ha₀,hb₀,ha₁,hb₁,he,mul_assoc (2*cos _) _ _,← pow_two,hb₁] at ht
  rcases hd a ha b hb hn with h|h
  · exact .inl (by rw [h] at ht;linarith)
  exact .inr (by nlinarith)

def SparseEdges (r : ℝ) (u : Fin N → Space) :=
  ∀ p ∈ cloud u, ‖p‖ < r-1 → ∀ q ∈ cloud u, ‖p-q‖ = 1 →
    (shared (cloud u) p q).card ≤ 4

theorem Twelve.sparse (ht : Twelve r u) : SparseEdges r u := by
  intro p _ hp q _ hpq
  apply common_four hpq
  intro a ha b hb hn
  have ha' : ‖a‖ < r := by
    have hh := norm_sub_le p (p-a)
    rw [sub_sub_cancel,(mem_filter.mp ha).2.1] at hh
    linarith
  by_cases hh : ‖a-b‖ < 63/50
  · exact .inl ((ht a (mem_filter.mp ha).1 ha').2 b
      (mem_filter.mpr ⟨mem_erase.mpr ⟨hn.symm,(mem_filter.mp hb).1⟩,hh⟩))
  exact .inr (le_of_not_gt hh)

end Liu.Fold.Align
end
end

/-! ## AnnularHull — Strict coverage in every direction of the ball of radius one half by a zero-deficit shell -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

def Surrounds (S : Finset Space) (p : Space) :=
  ∀ n : Space, n ≠ 0 → ∃ a ∈ S, ‖n‖/2 < ⟪n,a-p⟫

theorem surrounds (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X)
    (h : kappa X p = 0) : Surrounds (shell X p) p := by
  let T := insert p (shell X p)
  have hs : T ⊆ X := by
    intro a ha
    rcases mem_insert.mp ha with he|he
    · rwa [he]
    exact mem_of_mem_erase (mem_filter.mp he).1
  have ht : UnitSet T := fun _ ha _ hb hn => hx (hs ha) (hs hb) hn
  have hm : p ∈ T := mem_insert_self ..
  have hh : kappa T p = 0 := by
    have hn : p ∉ shell X p := fun he => (mem_erase.mp (mem_filter.mp he).1).1 rfl
    rw [kappa,show T.erase p = shell X p from erase_insert hn,shell_sum h,sub_self]
  intro n hn
  have hc := norm_pos_iff.mpr hn
  let d := ‖n‖⁻¹ • n
  have hd : ‖d‖ = 1 := by
    unfold d
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖n‖⁻¹),
      inv_mul_cancel₀ hc.ne']
  by_contra! he
  obtain ⟨h₁,h₂⟩ := Link.Depth.insert_once (w := d) (le_refl 1) ht hm (by rw [hd]) (by
    intro a ha
    rcases mem_insert.mp ha with ha|ha
    · rw [ha,sub_self,sub_zero,hd];norm_num
    have hq : ⟪d,a-p⟫ ≤ 1/2 := by
      unfold d
      rw [real_inner_smul_left,inv_mul_le_iff₀ hc]
      linarith [he a ha]
    rw [norm_sub_sq_real,hd,norm_sub_rev a p]
    nlinarith [shell_sep hx hp ha])
  have h₃ := hw _ h₁ _ (mem_insert_of_mem hm)
  rw [h₂,hh] at h₃
  norm_num [kiss] at h₃

theorem Surrounds.inside (h : Surrounds S p) (hs : S.Nonempty) :
    closedBall p (1/2) ⊆ poly S := by
  intro x hx
  by_contra hn
  obtain ⟨f,t,hf,ht⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (S : Set Space))
    (S.finite_toSet.isClosed_convexHull ℝ) hn
  let n := (InnerProductSpace.toDual ℝ Space).symm f
  have he (a) : ⟪n,a-p⟫ = f a - f p := by rw [inner_sub_right];simp [n]
  have hn' : n ≠ 0 := by
    obtain ⟨a,ha⟩ := hs
    intro hn'
    have h₁ := he a
    have h₂ := he x
    rw [hn',inner_zero_left] at h₁ h₂
    linarith [hf a (subset_convexHull ℝ _ ha)]
  obtain ⟨a,ha,ha'⟩ := h n hn'
  have hh := (real_inner_le_norm n (x-p)).trans (mul_le_mul_of_nonneg_left
    ((dist_eq_norm x p).symm.trans_le (mem_closedBall.mp hx)) (norm_nonneg _))
  rw [he] at ha' hh
  linarith [hf a (subset_convexHull ℝ _ ha)]

end Liu.Fold.Align
end
end

/-! ## AnnularExtend — Completing a shell triple while preserving the supporting equality -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber
open Chamber.Split
variable {N : ℕ} {A₀ : Finset (Finset (Fin N))} {u u' : Fin N → Space} {δ : ℝ}

def Supports (S : Finset Space) (p : Space) (T : Finset Space) :=
  T ⊆ S ∧ ∃ n : Space, (∀ a ∈ S, ⟪n,a-p⟫ ≤ 1) ∧ (∀ a ∈ T, ⟪n,a-p⟫ = 1)

theorem free_normal (ht : T.card < 3) (p : Space) :
    ∃ n : Space, n ≠ 0 ∧ ∀ a ∈ T, ⟪n,a-p⟫ = 0 := by
  let V := T.image fun a => a-p
  let H := Submodule.span ℝ (V : Set Space)
  have h : H ≠ ⊤ := by
    intro he
    have hf : finrank ℝ H ≤ V.card := by simpa [H] using finrank_span_le_card (R := ℝ) (V : Set Space)
    rw [he,finrank_top,finrank_euclideanSpace_fin] at hf
    exact ht.not_ge (hf.trans card_image_le)
  obtain ⟨n,hn,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp h)
  exact ⟨n,hne,fun a ha => (H.mem_orthogonal' n).mp hn _ (Submodule.subset_span
    (mem_image_of_mem (fun a => a-p) ha : a-p ∈ V))⟩

theorem Supports.extend (hs : Surrounds S p) (h : Supports S p T) (ht : T.card < 3) :
    ∃ a ∉ T, Supports S p (insert a T) := by
  obtain ⟨hi,n,hn,hn'⟩ := h
  obtain ⟨v,hv,hv'⟩ := free_normal ht p
  obtain ⟨q,hq,hq'⟩ := hs v hv
  let F := S.filter fun a => 0 < ⟪v,a-p⟫
  let rate := fun a => (1-⟪n,a-p⟫)/⟪v,a-p⟫
  obtain ⟨a,ha,hmin⟩ := exists_min_image F rate
    ⟨q,mem_filter.mpr ⟨hq,by linarith [norm_nonneg v]⟩⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  have hr : 0 ≤ rate a := div_nonneg (sub_nonneg.mpr (hn _ ha)) ha'.le
  refine ⟨a,fun hh => ha'.ne' (hv' _ hh),insert_subset ha hi,n+rate a • v,?_,?_⟩
  · intro b hb
    rw [inner_add_left,real_inner_smul_left]
    rcases le_or_gt ⟪v,b-p⟫ 0 with hh|hh
    · linarith [mul_nonpos_of_nonneg_of_nonpos hr hh,hn b hb]
    have hm := (le_div_iff₀ hh).mp (hmin b (mem_filter.mpr ⟨hb,hh⟩))
    linarith
  intro b hb
  rw [inner_add_left,real_inner_smul_left]
  rcases mem_insert.mp hb with he|he
  · rw [he]
    unfold rate
    rw [div_mul_cancel₀ _ ha'.ne']
    ring
  rw [hv' _ he,hn' _ he,mul_zero,add_zero]

theorem Supports.triple {T : Finset Space} (hs : Surrounds S p) (h : Supports S p T) (ht : T.card ≤ 3) :
    ∃ V, T ⊆ V ∧ V.card = 3 ∧ Supports S p V := by
  rcases ht.eq_or_lt with he|he
  · exact ⟨T,Subset.rfl,he,h⟩
  obtain ⟨a,ha,h'⟩ := h.extend hs he
  have hc := card_insert_of_notMem ha
  obtain ⟨V,hv,hc',hs'⟩ := Supports.triple hs h' (by omega)
  exact ⟨V,(subset_insert ..).trans hv,hc',hs'⟩
termination_by 3 - T.card
decreasing_by omega

end Liu.Fold.Align
end
end
