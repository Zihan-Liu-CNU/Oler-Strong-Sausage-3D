module

public import Packing.LayerTrace

/-! ## LayerCycle — Six separated horizontal unit vectors are cyclically tangent -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 
variable {m₀ : ℕ}

theorem sorted_six (hc : S.card = 6) (hu : ∀ x ∈ S, ‖x‖ = 1)
    (hf : ∀ x ∈ S, ⟪n,x⟫ = 0) (hn : ‖n‖ = 1) (hs : UnitSet S) :
    ∃ ix : Fin 6 ≃ ↥S, ∀ i, ‖(ix (finRotate 6 i)).val-(ix i).val‖ = 1 := by
  obtain ⟨θ,hθ,_,h⟩ := polar 0 hn
  have hp (x) (hx : x ∈ S) : high 0 n x = 0 ∧ width 0 n x = 1 := by
    simp [high,width,hf x hx,hu x hx]
  let e := (S.equivFinOfCardEq hc).symm
  let f := fun i => θ (e i)
  let ix := (Tuple.sort f).trans e
  let r := finRotate 6
  let a := fun i => θ (ix i)
  let d := fun i => a (r i)-a i + if i = Fin.last 5 then 2*π else 0
  have hs' : Monotone a := Tuple.monotone_sort f
  have hm (i : Fin 6) : π/3 ≤ d i ∧
      ‖(ix (r i)).val-(ix i).val‖^2 = 2-2*cos (d i) := by
    have hi : r i ≠ i := (by decide : ∀ i : Fin 6, finRotate 6 i ≠ i) i
    have he : cos (d i) = cos (θ (ix (r i))-θ (ix i)) := by
      change cos (a (r i)-a i + _) = cos (a (r i)-a i)
      split <;> simp [cos_add_two_pi]
    have ht := h (ix (r i)) (ix i)
    rw [(hp _ (ix (r i)).property).1,(hp _ (ix i).property).1,
      (hp _ (ix (r i)).property).2,(hp _ (ix i).property).2,← he] at ht
    refine ⟨?_,by linarith⟩
    have hg : 0 ≤ d i := by
      unfold d
      split
      · have h₁ : -π ≤ a (r i) := (hθ _).1
        have h₂ : a i ≤ π := (hθ _).2
        linarith
      · next hi => simpa only [add_zero] using sub_nonneg.mpr (hs' ((lt_finRotate_iff_ne_last i).mpr hi).le)
    by_contra! hl
    have hh := cos_lt_cos_of_nonneg_of_le_pi hg (by linarith [pi_pos]) hl
    rw [cos_pi_div_three] at hh
    linarith [hs (ix (r i)).property (ix i).property (fun he => hi (ix.injective (Subtype.ext he)))]
  have hsum : ∑ i, d i = ∑ _ : Fin 6, π/3 := by
    unfold d
    rw [sum_add_distrib,sum_sub_distrib,Equiv.sum_comp r a]
    simp
    ring
  refine ⟨ix,fun i => ?_⟩
  have he := (sum_eq_sum_iff_of_le (s := univ) (f := fun _ => π/3) (g := d)
    (fun j _ => (hm j).1)).mp hsum.symm i (mem_univ _)
  have h' := (hm i).2
  rw [← he,cos_pi_div_three] at h'
  change ‖(ix (r i)).val-(ix i).val‖ = 1
  nlinarith [norm_nonneg ((ix (r i)).val-(ix i).val)]

end Stratum

end Liu.Fold.Align
end
end

/-! ## LayerHex — Recovering the full hexagon from inner products of consecutive triples -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 
variable {m₀ : ℕ}

theorem Basis60.third (h : Basis60 n a b) (hu : ‖x‖ = 1) (hf : ⟪n,x⟫ = 0)
    (hh : ‖x-b‖ = 1) (hd : 1 ≤ ‖x-a‖^2) : x = b-a := by
  have hx : ⟪x,b⟫ = 1/2 := by
    have he := norm_sub_sq_real x b
    rw [hh,hu,h.snd] at he;linarith
  rw [norm_sub_sq_real,hu,h.fst] at hd
  have he := h.formula x
  rw [hf,hx,hu] at he
  have ha : ⟪x,a⟫ = -(1/2) := by nlinarith
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he := norm_sub_sq_real x (b-a)
  rw [hu,norm_sub_rev b a,h.diff,inner_sub_right,hx,ha] at he
  nlinarith

theorem six_hex (hc : S.card = 6) (hu : ∀ x ∈ S, ‖x‖ = 1)
    (hf : ∀ x ∈ S, ⟪n,x⟫ = 0) (hn : ‖n‖ = 1) (hs : UnitSet S) : Hex S n := by
  obtain ⟨ix,ht⟩ := sorted_six hc hu hf hn hs
  let r := finRotate 6
  let a := fun i => (ix i).val
  have hm (i) : a i ∈ S := (ix i).property
  have h (i) : Basis60 n (a i) (a (r i)) := ⟨hn,hu _ (hm _),hu _ (hm _),
    (norm_sub_rev _ _).trans (ht i),hf _ (hm _),hf _ (hm _)⟩
  have hd (i) : a (r (r i)) = a (r i) - a i := by
    have hi : r (r i) ≠ i := (by decide : ∀ i : Fin 6, finRotate 6 (finRotate 6 i) ≠ i) i
    exact (h i).third (hu _ (hm _)) (hf _ (hm _)) (ht (r i))
      (hs (hm _) (hm _) (fun he => hi (ix.injective (Subtype.ext he))))
  refine ⟨hc,hu,hf,?_,a (r 0),hm _,a 0,hm _,by rw [← hd];exact hm _,
    hn,hu _ (hm _),hu _ (hm _),ht _,hf _ (hm _),hf _ (hm _)⟩
  intro x hx
  obtain ⟨i,hi⟩ := ix.surjective ⟨x,hx⟩
  have he : a i = x := congrArg Subtype.val hi
  have hh := hm (r (r (r i)))
  rw [hd (r i),hd i,sub_right_comm,sub_self,zero_sub,he] at hh
  exact hh

theorem seed_of_six (ht : T ⊆ atSite X p) (hc : T.card = 6) (hu : ∀ x ∈ T, ‖x‖ = 1)
    (hf : ∀ x ∈ T, ⟪n,x⟫ = 0) (hn : ‖n‖ = 1) (hs : Shell (atSite X p)) : Seed X p n := by
  have hh := six_hex hc hu hf hn (fun _ ha _ hb => hs.sep (ht ha) (ht hb))
  unfold Seed
  rw [hh.belt ht hs]
  exact hh

end Stratum

end Liu.Fold.Align
end
end

/-! ## LayerMark — Recording the first layer and six distinct neighbors with fixed finite labels after translation -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

variable {N m : ℕ} {u : ℕ → ℕ} {w : Fin N → Space} {x₀ : ℕ → Fin N → Space}
  {n₀ : ℕ → Space} {i₀ k₀ j₀ : Fin N} {t₀ : Finset (Fin N)}

def SixAt (w : Fin N → Space) (n : Space) (i k : Fin N) (δ : ℝ) (T : Finset (Fin N)) :=
  T.card = 6 ∧ ∀ j ∈ T, j ≠ k ∧ dist (w j) (w k) ≤ 1+δ ∧ |⟪w j-w i,n⟫| ≤ δ

def Marked (w : Fin N → Space) (n : Space) (δ : ℝ) (i : Fin N) :=
  ‖w i‖ ≤ 3000 ∧ ∀ k, ‖w k‖ ≤ 50000 → |⟪w k-w i,n⟫| ≤ 0.1 → ∃ T, SixAt w n i k δ T

theorem Listing.mark (a : Listing 60000 N m) (h : FirstLayer a.X a.z (rate m))
    (hh : ‖a.coords i₀‖ ≤ 60) :
    ∃ n : Space, ‖n‖ = 1 ∧ ∃ i, Marked a.coords n (rate m) i := by
  have hd (i) : dist a.z (a.idx i).val = ‖a.coords i‖ := by
    rw [dist_comm,dist_eq_norm];rfl
  have he (i k) : a.coords i - a.coords k = (a.idx i).val - (a.idx k).val :=
    sub_sub_sub_cancel_right .. 
  obtain ⟨p,hp,h₁,n,hn,ht⟩ := h _ (a.idx i₀).property (by rwa [hd])
  obtain ⟨i,hi⟩ := a.idx.surjective ⟨p,hp⟩
  have heq : (a.idx i).val = p := congrArg Subtype.val hi
  subst p
  refine ⟨n,hn,i,(hd i).symm.trans_le h₁,?_⟩
  intro k h₁ h₂
  rw [he] at h₂
  obtain ⟨T,hT,hc,ht⟩ := ht _ (a.idx k).property ((hd k).trans_le h₁) h₂
  let f := fun b : ↥T => a.idx.symm ⟨b.val,hT b.property⟩
  have hf (b) : (a.idx (f b)).val = b.val := by simp [f]
  have hfi : Function.Injective f := fun b c h => Subtype.ext
    ((hf b).symm.trans ((congrArg (fun i => (a.idx i).val) h).trans (hf c)))
  refine ⟨T.attach.image f,by rw [card_image_of_injective _ hfi,card_attach,hc],?_⟩
  intro j hj
  obtain ⟨b,_,rfl⟩ := mem_image.mp hj
  obtain ⟨hn',hb,hb'⟩ := ht _ b.property
  refine ⟨fun h => hn' ((hf b).symm.trans (congrArg (fun i => (a.idx i).val) h)),?_,?_⟩
  · rwa [dist_eq_norm,he,hf,← dist_eq_norm]
  rwa [he,hf]

end Liu.Fold.Align
end
end

/-! ## LayerSixLimit — Preserving six distinct limiting indices by finite pigeonhole -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

variable {N m : ℕ} {u : ℕ → ℕ} {w : Fin N → Space} {x₀ : ℕ → Fin N → Space}
  {n₀ : ℕ → Space} {i₀ k₀ j₀ : Fin N} {t₀ : Finset (Fin N)}

theorem six_limit (hx : Tendsto x₀ atTop (𝓝 w)) (hn : Tendsto n₀ atTop (𝓝 n))
    (hu : Tendsto u atTop atTop)
    (hi : ∃ᶠ m in atTop, Marked (x₀ m) (n₀ m) (rate (u m)) i₀)
    (hk : ‖w k₀‖ < 50000) (hf : ⟪w k₀-w i₀,n⟫ = 0) :
    ∃ T, SixAt w n i₀ k₀ 0 T := by
  have hx' := tendsto_pi_nhds.mp hx
  have hm (j) := (((hx' j).sub (hx' i₀)).inner (𝕜 := ℝ) hn).abs
  have hk' := (hx' k₀).norm.eventually (gt_mem_nhds hk)
  have hf' := (hm k₀).eventually (gt_mem_nhds (show |⟪w k₀-w i₀,n⟫| < 0.1 by rw [hf];norm_num))
  have ht : ∃ᶠ m in atTop, ∃ T, SixAt (x₀ m) (n₀ m) i₀ k₀ (rate (u m)) T :=
    (hi.and_eventually (hk'.and hf')).mono fun m h =>
      h.1.2 k₀ (le_of_lt h.2.1) (le_of_lt h.2.2)
  obtain ⟨T,hT⟩ := frequently_exists.mp ht
  obtain ⟨m,hc⟩ := hT.exists
  refine ⟨T,hc.1,?_⟩
  intro j hj
  refine ⟨(hc.2 j hj).1,?_,?_⟩
  · exact le_of_tendsto_of_tendsto_of_frequently ((hx' j).dist (hx' k₀))
      (tendsto_const_nhds.add (rate_limit.comp hu)) (hT.mono fun m h => (h.2 _ hj).2.1)
  exact le_of_tendsto_of_tendsto_of_frequently (hm j) (rate_limit.comp hu)
    (hT.mono fun m h => (h.2 _ hj).2.2)

end Liu.Fold.Align
end
end

/-! ## LayerFinishDisk — A first-layer disk of prescribed radius from the six-site limit -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

variable {N m : ℕ} {u : ℕ → ℕ} {w : Fin N → Space} {x₀ : ℕ → Fin N → Space}
  {n₀ : ℕ → Space} {i₀ k₀ j₀ : Fin N} {t₀ : Finset (Fin N)}

open Stratum

theorem SixAt.seed (h : SixAt w n i₀ k₀ 0 t₀) (hx : Exact 60000 w) (hn : ‖n‖ = 1)
    (hk : ‖w k₀‖ < 50000) (hf : ⟪w k₀-w i₀,n⟫ = 0) :
    Seed (cloud w) (w k₀) n := by
  let d := fun j => w j - w k₀
  have hm (j) : w j ∈ cloud w := mem_image_of_mem _ (mem_univ j)
  have hu (j) (hj : j ∈ t₀) : ‖d j‖ = 1 := by
    obtain ⟨hh,hl,_⟩ := h.2 j hj
    rw [dist_eq_norm] at hl
    unfold d
    nlinarith [hx.apart j k₀ hh,norm_nonneg (w j-w k₀)]
  refine seed_of_six (T := t₀.image d) ?_ ?_ ?_ ?_ hn
    (atSite_shell hx.unit (hm _) (hx.tight (hm _) (by linarith)))
  · intro x hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    exact unit_here (by unfold d;rw [add_sub_cancel];exact hm _) (hu j hj)
  · exact (card_image_of_injective _ (show Function.Injective d from
      fun j k he => hx.inj (sub_left_inj.mp he))).trans h.1
  · intro x hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    exact hu j hj
  intro x hh
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
  have he := abs_nonpos_iff.mp (h.2 j hj).2.2
  rw [real_inner_comm,show d j = (w j-w i₀)-(w k₀-w i₀) by unfold d;abel,
    inner_sub_left,he,hf,sub_zero]

theorem disk_limit (hx : Tendsto x₀ atTop (𝓝 w)) (hn : Tendsto n₀ atTop (𝓝 n))
    (hu : Tendsto u atTop atTop) (he : Exact 60000 w) (hn' : ‖n‖ = 1)
    (hi : ∃ᶠ m in atTop, Marked (x₀ m) (n₀ m) (rate (u m)) i₀) :
    HasDisk 60000 w := by
  have hh := le_of_tendsto_of_frequently (tendsto_pi_nhds.mp hx i₀).norm
    (hi.mono fun m hm => hm.1)
  refine ⟨w i₀,mem_image_of_mem _ (mem_univ _),n,40000,by norm_num;linarith,
    by norm_num;linarith,?_⟩
  intro q hq hd hf
  obtain ⟨k,_,rfl⟩ := mem_image.mp hq
  have hk : ‖w k‖ < 50000 := by
    rw [dist_comm,dist_eq_norm] at hd
    norm_num at hd
    linarith [norm_le_norm_sub_add (w k) (w i₀)]
  rw [real_inner_comm] at hf
  obtain ⟨T,ht⟩ := six_limit hx hn hu hi hk hf
  exact ht.seed he hn' hk hf

end Liu.Fold.Align
end
end

/-! ## LayerCompact — Extracting a normal along a convergent subsequence of configurations -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

variable {N m : ℕ} {u : ℕ → ℕ} {w : Fin N → Space} {x₀ : ℕ → Fin N → Space}
  {n₀ : ℕ → Space} {i₀ k₀ j₀ : Fin N} {t₀ : Finset (Fin N)}

theorem sampled_disk (a : ∀ m, Listing 60000 N (u m))
    (h : ∀ m, FirstLayer (a m).X (a m).z (rate (u m)))
    (hu : Tendsto u atTop atTop) (hx : Tendsto (fun m => (a m).coords) atTop (𝓝 w))
    (he : Exact 60000 w) (ha : ∃ p ∈ cloud w, ‖p‖ ≤ 53) : HasDisk 60000 w := by
  obtain ⟨p,hp,hh⟩ := ha
  obtain ⟨k,_,rfl⟩ := mem_image.mp hp
  have ht : ∀ᶠ m in atTop, ‖(a m).coords k‖ ≤ 60 :=
    ((tendsto_pi_nhds.mp hx k).norm.eventually (gt_mem_nhds (by linarith : ‖w k‖ < 60))).mono
      (fun _ h => le_of_lt h)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ht
  let l := fun m : ℕ => m+M
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun m => Nat.le_add_right m M) tendsto_id
  choose n hn hm using fun m => (a (l m)).mark (h _) (hM _ (Nat.le_add_left M m))
  have hc : IsCompact (sphere (0:Space) 1) := isCompact_sphere _ _
  obtain ⟨b,hb,v,hv,hn'⟩ := hc.tendsto_subseq (x := n)
    (fun m => by simpa [mem_sphere] using hn m)
  have hh : ∃ᶠ m in atTop, ∃ i, Marked (a (l (v m))).coords (n (v m)) (rate (u (l (v m)))) i :=
    (Eventually.of_forall fun m => hm (v m)).frequently
  obtain ⟨i,hi⟩ := frequently_exists.mp hh
  have hv' := hl.comp hv.tendsto_atTop
  exact disk_limit (hx.comp hv') hn' (hu.comp hv') he (by simpa [mem_sphere] using hb) hi

end Liu.Fold.Align
end
end

/-! ## LayerWitness — Retaining the physical first layer along counterexamples with rate tending to zero -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {r₀ s₀ : ℝ}
theorem layer_witness (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (hn : ¬ Estimate r₀ s₀)
    (m : ℕ) : ∃ H : Witness 60000 m, FirstLayer H.X H.z (rate m) := by
  let r : ℝ := 60000
  let B : ℝ := m
  have hb : 0 ≤ B := by unfold B;positivity
  have hr' : 52 ≤ r := by norm_num [r]
  let η := rate m / 10000000000
  have hh : 0 < η := div_pos (rate_pos _) (by norm_num)
  have hrm : rate m ≤ 1 := by unfold rate;rw [div_le_iff₀ (by positivity)];linarith
  have hη : η ≤ rate m := by unfold η;linarith [rate_pos m]
  let R := 3*(r+5)+30
  obtain ⟨l,hl,_,hR,K,hk,h,t,ht,_,Y,hy,u,_,H⟩ :=
    Rim.obstruction hw hs hr hrs hn R 0 0 (small_pos R hh) (factor_nn hb)
  obtain ⟨v,hv⟩ := construct hw hs hy.1 (hk.1.image (by fun_prop)) hy.2 u.support
    (show (6912:ℝ) ≤ l by exact_mod_cast hl)
  obtain ⟨j,d⟩ := H v hv.toCoherent
  have he := d.flat.2
  have hu := he.trans_le (small_le R η)
  have hj := d.boundary
  have hf : factor B * u.ctl.e j < flux v j :=
    lt_of_le_of_lt (le_add_of_nonneg_left (div_nonneg d.loss.1 (price_pos R).le)) d.strict
  have hp := lt_of_le_of_lt (mul_nonneg (factor_nn hb) d.flat.1) hf
  have he' : u.ctl.e j ≤ 1 := by linarith
  obtain ⟨hd,hpos⟩ := boundary_only u v hv hj he' hw hs hy.1 hp
  obtain ⟨i,hi⟩ := has_active v hp
  obtain ⟨k,hk',hg⟩ := select_pair u v hv hj he' hd hw hs hb hpos hf hi
  let w := labels v i j
  let φ := taskFun v i k
  have ht' := probe u v hv hj he' hd hi k
  obtain ⟨p,hp'⟩ := found (w := w) (φ := φ) (separated_copies v k)
    (separated_copies v i) (sub_pos.mp ((mul_nonneg hb hpos.le).trans_lt hg)).ne'
  have aux (m' : Grid) (hm : m' ∈ activeGrid v j) :
      ∀ a ∈ Rim.reflected v m', dist (point j) a ≤ r+5 → kappa (Rim.reflected v m') a < rate m :=
    fun a ha ha' => (both_sides u v hv hj hd hk hr hrs h hy.1 (wide hl) ht hh
      (by linarith : 0 ≤ r+5) (le_refl R) hR d hm
      (close_wall u v hv hj he' hd hi hm hp') ha ha').trans_le hη
  obtain ⟨h₁,h₂,_⟩ := d.mates k (mem_filter.mp hk').1 (mem_filter.mp hk').2 i
    (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have he'' : u.ctl.e j < 0.05 := by linarith
  obtain ⟨hx,hx'⟩ := cut hw hs (separated_copies v k) hr' (le_refl R) he'' h₁ (aux k hk') ht'
  obtain ⟨hy2,hy'⟩ := cut hw hs (separated_copies v i) hr' (le_refl R) he'' h₂ (aux i hi) ht'
  obtain ⟨σ,hσ⟩ := pairs (separated_copies v k) (separated_copies v i) j (r+4) he''
  refine ⟨⟨point j,_,_,hx,hy2,_,hpos,he.trans_le ((small_eta R hh).trans hη),σ,hσ,_,_,ht',?_⟩,?_⟩
  · rw [hx',hy']
    exact hg
  have hm := small_eta R hh
  have hsmall : small R η ≤ 0.000000001 := by unfold η at hm;linarith
  refine trace_layer u v hk hr hrs h hy.1 (wide hl) ht d hv hd hk' hsmall hR hw
    (by norm_num [R,r]) (close_wall u v hv hj he' hd hi hk' hp')
    (by linarith only [hm,show 3000000*η ≤ rate m by unfold η;linarith [rate_pos m] ]) (filter_subset ..) ?_
  intro a ha h₀
  obtain ⟨_,b,hb,hl',_⟩ := mem_filter.mp (h₁ a ha (by unfold R r;linarith))
  exact mem_filter.mpr ⟨ha,b,hb,hl',Or.inl (by unfold r;linarith)⟩

end Liu.Fold.Align
end
end

/-! ## LayerConclude — Extracting the first layer from actual counterexamples to complete the geometry of Theorem A -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

variable {r₀ s₀ : ℝ}

theorem marked_sequence (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (hn : ¬ Estimate r₀ s₀) :
    ∃ (N : ℕ) (u : ℕ → ℕ) (a : ∀ m, Listing 60000 N (u m)),
      Tendsto u atTop atTop ∧ ∀ m, FirstLayer (a m).X (a m).z (rate (u m)) := by
  choose H hh using layer_witness hw hs hr hrs hn
  let c := fun m => (⟨(H m).X.card, Nat.lt_succ_of_le ((H m).hx.cap (by norm_num))⟩ :
    Fin (Mesh.siteCap (60000+4)+1))
  obtain ⟨n,hn⟩ := Finite.exists_infinite_fiber c
  have hv (m : ℕ) : ∃ b, c b = n ∧ m < b := (Set.infinite_coe_iff.mp hn).exists_gt m
  choose u hu h using hv
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono (fun m => (h m).le) tendsto_id
  have he (m) : (H (u m)).X.card = n.val := congrArg Fin.val (hu m)
  exact ⟨n.val,u,fun m => ⟨H (u m),
    (Fin.castOrderIso (he m).symm).toEquiv.trans (H (u m)).X.equivFin.symm⟩,ht,fun m => hh (u m)⟩

theorem layer_estimate (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) : Rim.Estimate r₀ s₀ := by
  by_contra hn
  obtain ⟨N,u,a,hu,h⟩ := marked_sequence hw hs hr hrs hn
  have hc : IsCompact {x : Fin N → Space | ∀ i, x i ∈ closedBall 0 (60000+4)} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  obtain ⟨x,_,v,hv,hx⟩ := hc.tendsto_subseq (x := fun m => (a m).coords)
    (fun m i => (a m).compact i)
  have ht := hu.comp hv.tendsto_atTop
  have he := zero_limit hw ht (fun m => a (v m)) hx
  have hh := not_regular ht (fun m => a (v m)) hx
  have ha := anchor hw hs hh
  have hd := sampled_disk (fun m => a (v m)) (fun m => h _) ht hx he ha
  have hm := margin hw he (by norm_num) ha
  obtain ⟨A₀,hA⟩ := (hd.regular hw he (by norm_num) hm).static he.inj
  obtain ⟨_,_,hδ,hf⟩ := hA.tilings he.inj he.unit
  exact hh (room_local (min_law hf hδ he hw hs))

end Liu.Fold.Align
end
end
