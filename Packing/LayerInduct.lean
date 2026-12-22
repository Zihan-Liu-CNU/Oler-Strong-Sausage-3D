module

public import Packing.LayerIdentify

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## LayerCoincide — Equilateral triangles with the same orientation and height coincide if they share a vertex -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

theorem coords_three (h₁ : A+B+C = 2)
    (h₂ : 1 = 4*((A-B)^2+(A-C)^2-(A-B)*(A-C)))
    (h₃ : A = 1/2 ∨ B = 1/2 ∨ C = 1/2) :
    A = 1 ∨ B = 1 ∨ C = 1 := by
  have hs : A*B+B*C+C*A = 5/4 := by
    have he : (A+B+C)^2 = 4 := by rw [h₁];norm_num
    linarith
  have ht : (1-A)*(1-B)*(1-C) = 0 := by
    rw [show (1-A)*(1-B)*(1-C) = 1-(A+B+C)+(A*B+B*C+C*A)-A*B*C by ring,h₁,hs]
    rcases h₃ with ha|ha|ha
    · rw [ha] at h₁ hs ⊢;linarith
    · rw [ha] at h₁ hs ⊢;linarith
    rw [ha] at h₁ hs ⊢;linarith
  simp only [mul_eq_zero] at ht
  rcases ht with (ha|ha)|ha
  · left;linarith
  · right;left;linarith
  right;right;linarith

theorem dot_one (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hh : ⟪p,x⟫ = 1) : p = x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,hp,hx,hh];norm_num

theorem Tri.unique_point (h : Tri T n) (hn : ‖n‖ = 1)
    (hp : ‖p‖ = 1) (hz : ⟪n,p⟫ = H) (ha : a ∈ T) (hd : ⟪p,a⟫ = 1/2) : p ∈ T := by
  obtain ⟨x,y,z,h₁,h₂,h₃,hx,hy,hz',he,hs⟩ := h.expand
  have hf := (h.frame hn hx hy hz' h₁ h₂ h₃).formula p
  rw [hp,hz,H_sq,inner_sub_right,inner_sub_right] at hf
  have hv : ⟪p,x⟫+⟪p,y⟫+⟪p,z⟫ = 2 := by
    rw [← inner_add_right,← inner_add_right,hs,real_inner_smul_right,real_inner_comm n p,hz]
    linarith [H_sq]
  have hh : ⟪p,x⟫ = 1/2 ∨ ⟪p,y⟫ = 1/2 ∨ ⟪p,z⟫ = 1/2 := by
    rw [he] at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> tauto
  rcases coords_three hv (by linarith only [hf]) hh with hm|hm|hm
  · rwa [dot_one hp (h.unit _ hx) hm]
  · rwa [dot_one hp (h.unit _ hy) hm]
  rwa [dot_one hp (h.unit _ hz') hm]

theorem Tri.unique (h : Tri T n) (h' : Tri S n) (hn : ‖n‖ = 1)
    (ht : a ∈ T) (hs : a ∈ S) : S = T := by
  refine eq_of_subset_of_card_le ?_ (by rw [h.count,h'.count])
  intro p hp
  by_cases he : p = a
  · rwa [he]
  exact h.unique_point hn (h'.unit _ hp) (h'.level _ hp) ht (h'.dot _ hp _ hs he)

end Stratum

end Liu.Fold.Align

/-! ## LayerShift — Translating the shell to coordinates centered at the origin -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

def atSite (X : Finset Space) (p : Space) := (shell X p).image (fun q => q-p)

theorem here (hq : q ∈ shell X p) : q-p ∈ atSite X p :=
  mem_image_of_mem (fun q => q-p) hq

theorem point_of (hq : q ∈ atSite X p) : p+q ∈ X := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  rw [add_sub_cancel]
  exact mem_of_mem_erase (mem_filter.mp hy).1

theorem unit_here (hq : p+q ∈ X) (hd : ‖q‖ = 1) : q ∈ atSite X p := by
  have hn : p+q ≠ p := fun he => by
    have hh := add_left_cancel (show p+q = p+0 by rwa [add_zero])
    rw [hh,norm_zero] at hd;norm_num at hd
  exact mem_image.mpr ⟨p+q,mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hq⟩,
    by rw [norm_sub_rev,add_sub_cancel_left,hd];norm_num⟩,add_sub_cancel_left ..⟩

theorem atSite_shell (hx : UnitSet X) (hp : p ∈ X) (he : kappa X p = 0) : Shell (atSite X p) := by
  constructor
  · intro a ha b hb hn
    have hh := hx (point_of ha) (point_of hb) (show p+a ≠ p+b from fun h => hn (add_left_cancel h))
    change 1 ≤ ‖(p+a)-(p+b)‖^2 at hh
    rwa [add_sub_add_left_eq_sub] at hh
  · intro x hx'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx'
    rw [norm_sub_rev]
    exact ⟨shell_sep hx hp hq,by linarith [(mem_filter.mp hq).2]⟩
  unfold atSite
  rw [sum_image (show Set.InjOn (fun x => x-p) ↑(shell X p) from
    fun x _ y _ he => sub_left_inj.mp he)]
  refine (sum_congr rfl ?_).trans (shell_sum he)
  intro q _
  rw [value,value,zero_sub,norm_neg,norm_sub_rev]

def Seed (X : Finset Space) (p n : Space) := Hex (belt (atSite X p) n) n

theorem Seed.stack (h : Seed X p n) (hx : UnitSet X) (hp : p ∈ X)
    (he : kappa X p = 0) : Stack (atSite X p) n :=
  Hex.stack h (filter_subset ..) (atSite_shell hx hp he)

theorem Seed.excludes (h : Seed X p n) (hx : UnitSet X) (hp : p ∈ X)
    (he : kappa X p = 0) :
    (shell X p).card = 12 ∧ ∀ x ∈ shell X p, ‖p-x‖ = 1 := by
  have hs := h.stack hx hp he
  have hc := hs.twelve
  rw [atSite,card_image_of_injective _ (show Function.Injective (fun x : Space => x-p)
    from fun x y h => sub_left_inj.mp h)] at hc
  exact ⟨hc,fun x h => by rw [norm_sub_rev];exact hs.contacts (here h)⟩

theorem Stack.agree (h : Stack (atSite X p) n) (ha : a ∈ belt (atSite X p) n)
    (hk : Stack (atSite X (p+a)) n) :
    above (atSite X (p+a)) n = above (atSite X p) n := by
  have he := ha
  rw [h.edges] at he
  obtain ⟨x,hx,y,hy,_,he⟩ := mem_diffs.mp he
  refine h.upper.unique hk.upper h.ring.axis_unit hy (mem_filter.mpr ⟨unit_here ?_ (h.upper.unit _ hy),
    (mem_filter.mp hy).2⟩)
  rw [he,add_assoc,sub_add_cancel]
  exact point_of (mem_filter.mp hx).1

end Stratum

end Liu.Fold.Align

/-! ## LayerStep — Six same-layer neighbors supply the six new contacts in adjacent layers -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

def Patch (X : Finset Space) (p n : Space) :=
  Stack (atSite X p) n ∧ ∀ a ∈ belt (atSite X p) n, Stack (atSite X (p+a)) n

theorem Patch.rev (h : Patch X p n) : Patch X p (-n) := by
  refine ⟨h.1.rev,?_⟩
  rw [belt_neg]
  exact fun a ha => (h.2 a ha).rev

theorem Patch.shift (h : Patch X p n) (ha : a ∈ belt (atSite X p) n)
    (hx : x ∈ above (atSite X p) n) : p+a+x ∈ X := by
  have hx' : x ∈ above (atSite X (p+a)) n := by rw [h.1.agree ha (h.2 _ ha)];exact hx
  exact point_of (mem_filter.mp hx').1

theorem Patch.side (h : Patch X p n) (hx : x ∈ above (atSite X p) n)
    (hu : Shell (atSite X (p+x))) :
    Stack (atSite X (p+x)) n ∧ belt (atSite X (p+x)) n = belt (atSite X p) n ∧
      ∀ a ∈ belt (atSite X p) n, x ∈ atSite X (p+a) := by
  have hs : belt (atSite X p) n ⊆ atSite X (p+x) := by
    intro a ha
    exact unit_here (by rw [add_right_comm];exact h.shift ha hx) (h.1.ring.unit _ ha)
  exact ⟨h.1.ring.stack hs hu,h.1.ring.belt hs hu,
    fun a ha => unit_here (h.shift ha hx) (h.1.upper.unit _ hx)⟩

theorem Patch.step (h : Patch X p n) (hx : x ∈ atSite X p)
    (hu : Shell (atSite X (p+x))) :
    Stack (atSite X (p+x)) n ∧
      ∀ a ∈ belt (atSite X (p+x)) n,
        ∃ b ∈ belt (atSite X p) n, ∃ y ∈ atSite X (p+b), p+x+a = p+b+y := by
  rcases split_member n hx with he|he|he
  · exact ⟨h.2 _ he,fun a ha => ⟨x,he,a,(mem_filter.mp ha).1,rfl⟩⟩
  · obtain ⟨hs,hb,hh⟩ := h.side he hu
    rw [hb]
    exact ⟨hs,fun a ha => ⟨a,ha,x,hh _ ha,add_right_comm ..⟩⟩
  obtain ⟨hs,hb,hh⟩ := h.rev.side he hu
  rw [belt_neg,belt_neg] at hb
  rw [belt_neg] at hh
  rw [hb]
  exact ⟨by simpa using hs.rev,fun a ha => ⟨a,ha,x,hh _ ha,add_right_comm ..⟩⟩

end Stratum

end Liu.Fold.Align

/-! ## LayerExposed — A supporting plane cannot meet both the upper and lower layers -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

def Ceiling (S : Finset Space) (f : Space) := ∀ x ∈ S, ⟪f,x⟫ ≤ 1

theorem Stack.comparison (h : Stack S n) (hf : Ceiling S f)
    (ha : a ∈ above S n) (hb : b ∈ above S n) : ⟪f,a⟫-⟪f,b⟫ ≤ 1 := by
  by_cases he : a = b
  · rw [he,sub_self];norm_num
  rw [← inner_sub_right]
  exact hf _ (mem_filter.mp (h.edge ha hb he)).1

theorem Stack.top (h : Stack S n) (hf : Ceiling S f) (ha : a ∈ above S n)
    (he : ⟪f,a⟫ = 1) : 0 < ⟪f,n⟫ := by
  have ht : 0 < ∑ x ∈ above S n, ⟪f,x⟫ := by
    refine sum_pos' (fun x hx => ?_) ⟨a,ha,by linarith⟩
    linarith [h.comparison hf ha hx]
  rw [← inner_sum,h.upper.sum,real_inner_smul_right] at ht
  exact pos_of_mul_pos_right ht (by have := H_pos;positivity)

theorem Stack.not_both (h : Stack S n) (hf : Ceiling S f)
    (ha : a ∈ above S n) (hb : b ∈ above S (-n)) (he : ⟪f,a⟫ = 1)
    (he' : ⟪f,b⟫ = 1) : False := by
  have hl := h.top hf ha he
  have hr := h.rev.top hf hb he'
  rw [inner_neg_right] at hr
  linarith

theorem four_three (hc : T.card = 3) (ha : a ∈ T) (hb : b ∈ T) (hx : x ∈ T)
    (hy : y ∈ T) (hab : a ≠ b) (hxy : x ≠ y) (hay : a ≠ y) (hxb : x ≠ b) :
    a = x ∨ b = y := by
  by_contra! hn
  have ht : ({a,b,x,y} : Finset Space) ⊆ T := insert_subset ha (insert_subset hb (insert_subset hx (singleton_subset_iff.mpr hy)))
  have hm := card_le_card ht
  rw [card_insert_of_notMem (by simp [hab,hn.1,hay]),card_insert_of_notMem
    (by simp [hxb.symm,hn.2]),card_insert_of_notMem (by simp [hxy]),card_singleton,hc] at hm
  omega

theorem Stack.flat_pair (h : Stack S n) (hf : Ceiling S f)
    (ha : a ∈ belt S n) (hb : b ∈ belt S n) (he : ⟪f,a⟫ = 1)
    (he' : ⟪f,b⟫ = 1) (hne : a ≠ b) : ‖a-b‖ = 1 := by
  rw [h.edges] at ha hb
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_diffs.mp ha
  obtain ⟨z,hz,i,hi,hzi,rfl⟩ := mem_diffs.mp hb
  rw [inner_sub_right] at he he'
  have hxi : x ≠ i := by rintro rfl;linarith [h.comparison hf hz hy]
  have hzy : z ≠ y := by rintro rfl;linarith [h.comparison hf hx hi]
  rcases four_three h.upper.count hx hy hz hi hxy hzi hxi hzy with hh|hh
  · subst z
    rw [sub_sub_sub_cancel_left]
    exact h.upper.dist hi hy (by rintro rfl;exact hne rfl)
  subst i
  rw [sub_sub_sub_cancel_right]
  exact h.upper.dist hx hz (by rintro rfl;exact hne rfl)

end Stratum

end Liu.Fold.Align

/-! ## LayerFour — Four common contacts for nonadjacent supporting sites in the same and upper layers -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

theorem four_close (hp : p ∈ S) (hx : p+x ∈ S) (hy : p+y ∈ S)
    (hz : p+z ∈ S) (h₁ : ‖x‖ = 1) (h₂ : ‖y‖ = 1) (h₃ : ‖z‖^2 = 2) (hne : x ≠ y) :
    4 ≤ S.card := by
  have hm : ({p,p+x,p+y,p+z} : Finset Space) ⊆ S :=
    insert_subset hp (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
  have hx' : x ≠ 0 := by rintro rfl;norm_num at h₁
  have hy' : y ≠ 0 := by rintro rfl;norm_num at h₂
  have hz' : z ≠ 0 := by rintro rfl;norm_num at h₃
  have hxz : x ≠ z := by rintro rfl;rw [h₁] at h₃;norm_num at h₃
  have hyz : y ≠ z := by rintro rfl;rw [h₂] at h₃;norm_num at h₃
  refine le_trans ?_ (card_le_card hm)
  rw [card_insert_of_notMem (by simp [hx',hy',hz']),card_insert_of_notMem (by simp [hne,hxz]),
    card_insert_of_notMem (by simp [hyz]),card_singleton]

def GoodPair (X : Finset Space) (p a b : Space) :=
  ‖a-b‖^2 = 2 ∧ 4 ≤ (shared X (p+a) (p+b)).card

theorem GoodPair.swap (h : GoodPair X p a b) : GoodPair X p b a := by
  have he : shared X (p+b) (p+a) = shared X (p+a) (p+b) := by
    ext x;simp only [shared,mem_filter];tauto
  rw [GoodPair,he,norm_sub_rev b a]
  exact h

theorem Patch.mixed (h : Patch X p n) (hp : p ∈ X) (hf : Ceiling (atSite X p) f)
    (ha : a ∈ belt (atSite X p) n) (hb : b ∈ above (atSite X p) n)
    (he : ⟪f,a⟫ = 1) (he' : ⟪f,b⟫ = 1) (hd : ‖a-b‖ ≠ 1) : GoodPair X p a b := by
  have heq := ha
  rw [h.1.edges] at heq
  obtain ⟨x,hx,y,hy,hxy,hxy'⟩ := mem_diffs.mp heq
  have hu := h.1.upper
  have hxb : x ≠ b := by
    rintro rfl
    rw [hxy',sub_right_comm,sub_self,zero_sub,norm_neg,hu.unit _ hy] at hd
    exact hd rfl
  have hyb : y ≠ b := by
    rintro rfl
    rw [hxy',inner_sub_right] at he
    linarith [hf _ (mem_filter.mp hx).1]
  have hax := h.1.ring.unit _ ha
  have hbx := hu.unit _ hb
  have hz : ⟪a,b⟫ = 0 := by
    rw [hxy',inner_sub_left,hu.dot _ hx _ hb hxb,hu.dot _ hy _ hb hyb,sub_self]
  have h₁ : ‖a-b‖^2 = 2 := by rw [norm_sub_sq_real,hz,hax,hbx];norm_num
  have h₂ : ‖a+b‖^2 = 2 := by rw [norm_add_sq_real,hz,hax,hbx];norm_num
  have hneq : x ≠ b-y := by
    intro he
    have ht := hu.level _ hx
    rw [he,inner_sub_right,hu.level _ hb,hu.level _ hy] at ht
    linarith [H_pos]
  refine ⟨h₁,four_close (p := p) (x := x) (y := b-y) (z := a+b) ?_ ?_ ?_ ?_
    (hu.unit _ hx) (hu.dist hb hy hyb.symm) h₂ hneq⟩
  · exact mem_filter.mpr ⟨hp,by rw [add_sub_cancel_left,hax],by rw [add_sub_cancel_left,hbx]⟩
  · refine mem_filter.mpr ⟨point_of (mem_filter.mp hx).1,?_,?_⟩
    · rw [add_sub_add_left_eq_sub,hxy',sub_right_comm,sub_self,zero_sub,norm_neg,hu.unit _ hy]
    rw [add_sub_add_left_eq_sub,hu.dist hb hx hxb.symm]
  · refine mem_filter.mpr ⟨point_of (mem_filter.mp (h.1.edge hb hy hyb.symm)).1,?_,?_⟩
    · rw [add_sub_add_left_eq_sub,hxy',sub_sub_sub_cancel_right,hu.dist hx hb hxb]
    rw [add_sub_add_left_eq_sub,sub_sub_cancel,hu.unit _ hy]
  exact mem_filter.mpr ⟨by rw [← add_assoc];exact h.shift ha hb,
    by rw [add_sub_add_left_eq_sub,← sub_sub,sub_self,zero_sub,norm_neg,hbx],
    by rw [add_sub_add_left_eq_sub,add_comm a b,← sub_sub,sub_self,zero_sub,norm_neg,hax]⟩

end Stratum

end Liu.Fold.Align

/-! ## LayerClose — The ring and its same-layer neighborhood exclude both types of bad triples -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 

theorem Patch.pair (h : Patch X p n) (hp : p ∈ X) (hf : Ceiling (atSite X p) f)
    (ha : a ∈ atSite X p) (hb : b ∈ atSite X p)
    (he : ⟪f,a⟫ = 1) (he' : ⟪f,b⟫ = 1) (hne : a ≠ b) (hd : ‖a-b‖ ≠ 1) :
    GoodPair X p a b := by
  have hd' : ‖b-a‖ ≠ 1 := by rwa [norm_sub_rev]
  rcases split_member n ha with h₁|h₁|h₁ <;> rcases split_member n hb with h₂|h₂|h₂
  · exact (hd (h.1.flat_pair hf h₁ h₂ he he' hne)).elim
  · exact h.mixed hp hf h₁ h₂ he he' hd
  · exact h.rev.mixed hp hf (by rwa [belt_neg]) h₂ he he' hd
  · exact (h.mixed hp hf h₂ h₁ he' he hd').swap
  · exact (hd (h.1.upper.dist h₁ h₂ hne)).elim
  · exact (h.1.not_both hf h₁ h₂ he he').elim
  · exact (h.rev.mixed hp hf (by rwa [belt_neg]) h₁ he' he hd').swap
  · exact (h.1.not_both hf h₂ h₁ he' he).elim
  exact (hd (h.1.lower.dist h₁ h₂ hne)).elim

theorem Patch.diagonal (h : Patch X p n) (hp : p ∈ X)
    (ht : Supports (shell X p) p T) (hn : ¬ MutuallyTouching (insert p T)) :
    (∀ c ∈ T, ‖p-c‖ = 1) ∧ LongPair X T := by
  obtain ⟨hs,f,hf,hT⟩ := ht
  have hu (c) (hc : c ∈ T) : ‖p-c‖ = 1 := by
    rw [norm_sub_rev]
    exact h.1.contacts (here (hs hc))
  have hh : Ceiling (atSite X p) f := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hf _ hy
  have off : ¬ MutuallyTouching T := by
    intro ho
    apply hn
    intro a ha b hb hne
    rcases mem_insert.mp ha with ea|ha' <;> rcases mem_insert.mp hb with eb|hb'
    · exact (hne (ea.trans eb.symm)).elim
    · rw [ea,dist_eq_norm,hu b hb']
    · rw [eb,dist_comm,dist_eq_norm,hu a ha']
    exact ho a ha' b hb' hne
  unfold MutuallyTouching at off
  push Not at off
  obtain ⟨a,ha,b,hb,hne,hd⟩ := off
  rw [dist_eq_norm] at hd
  have he := h.pair hp hh (here (hs ha)) (here (hs hb)) (hT _ ha) (hT _ hb)
    (fun hh => hne (sub_left_inj.mp hh)) (by rwa [sub_sub_sub_cancel_right])
  rw [GoodPair,add_sub_cancel,add_sub_cancel,sub_sub_sub_cancel_right] at he
  exact ⟨hu,a,ha,b,hb,he.1.ge,he.2⟩

end Stratum

end Liu.Fold.Align

/-! ## LayerInduct — Propagation from a finite planar disk into all adjacent layers -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Local
namespace Stratum
variable {l k u v d z' c m g α β : ℝ} {i j f c₀ e₀ : Space} 
variable {m₀ : ℕ}

def Thick (X : Finset Space) (p n : Space) : ℕ → Prop
  | 0 => Stack (atSite X p) n
  | k+1 => Stack (atSite X p) n ∧ ∀ a ∈ belt (atSite X p) n, Thick X (p+a) n k

def Interior (X : Finset Space) (p : Space) (m : ℕ) :=
  ∀ q ∈ X, dist p q ≤ m → Shell (atSite X q)

theorem Interior.shift (h : Interior X p (m₀+1)) (ha : ‖a‖ = 1) :
    Interior X (p+a) m₀ := by
  intro q hq hd
  apply h _ hq
  have he : dist p (p+a) = 1 := by rw [dist_comm,dist_eq_norm,add_sub_cancel_left,ha]
  push_cast
  linarith [dist_triangle p (p+a) q]

theorem Interior.mono (h : Interior X p m₀) {k : ℕ} (hk : k ≤ m₀) : Interior X p k :=
  fun q hq hd => h q hq (hd.trans (Nat.cast_le.mpr hk))

theorem Thick.center (h : Thick X p n m₀) : Stack (atSite X p) n := by
  cases m₀ with
  | zero => exact h
  | succ k => exact h.1

theorem Thick.patch (h : Thick X p n (m₀+1)) : Patch X p n :=
  ⟨h.1,fun a ha => Thick.center (h.2 a ha)⟩

theorem Thick.next (h : Thick X p n (m₀+1)) (hi : Interior X p (m₀+1))
    (hx : x ∈ atSite X p) : Thick X (p+x) n m₀ := by
  induction m₀ generalizing p x with
  | zero =>
    exact (h.patch.step hx (hi _ (point_of hx) (by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,h.center.contacts hx];norm_num))).1
  | succ k ih =>
    have ht := h.patch.step hx (hi _ (point_of hx) (by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,h.center.contacts hx];push_cast;linarith))
    refine ⟨ht.1,fun a ha => ?_⟩
    obtain ⟨b,hb,y,hy,he⟩ := ht.2 a ha
    rw [he]
    exact ih (h.2 _ hb) (hi.shift (h.center.ring.unit _ hb)) hy

def Disk (X : Finset Space) (p n : Space) (m : ℕ) :=
  ∀ q ∈ X, dist p q ≤ m → ⟪n,q-p⟫ = 0 → Seed X q n

theorem Disk.start (h : Disk X p n m₀) (hp : p ∈ X)
    (hi : Interior X p m₀) : Thick X p n m₀ := by
  have hh (p) (h : Disk X p n m₀) (hp : p ∈ X) (hi : Interior X p m₀) :
      Stack (atSite X p) n :=
    Hex.stack (h p hp (by simp) (by simp)) (filter_subset ..) (hi p hp (by simp))
  have hc := hh _ h hp hi
  clear hh
  induction m₀ generalizing p with
  | zero => exact hc
  | succ k ih =>
    refine ⟨hc,fun a ha => ?_⟩
    have ha' := hc.ring.unit _ ha
    have hp' := point_of (mem_filter.mp ha).1
    have hi' := hi.shift ha'
    have hd : Disk X (p+a) n k := by
      intro q hq hq' he
      apply h _ hq
      · have hh : dist p (p+a) = 1 := by rw [dist_comm,dist_eq_norm,add_sub_cancel_left,ha']
        push_cast
        linarith [dist_triangle p (p+a) q]
      rw [show q-p = q-(p+a)+a by abel,inner_add_right,he,hc.ring.flat _ ha,zero_add]
    exact ih hd hp' hi' (Hex.stack (hd _ hp' (by simp) (by simp)) (filter_subset ..)
      (hi' _ hp' (by simp)))

end Stratum

end Liu.Fold.Align
