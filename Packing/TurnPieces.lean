module

public import Packing.TurnRank
public import Packing.TwoAngle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology

/-! ## TurnVertex — Finitely many intersections inside the cutoff ball and an ascending edge -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}


def nodes (V : Finset Space) : Set Space := {z | 3 ≤ (face V z).card}
def vertex (V : Finset Space) (t : ℝ) : Set Space :=
  {z | z ∈ nodes V ∧ Good V z ∧ t*‖z‖ < 1}

theorem rigid (hv : Unit V) (hz : z ∈ nodes V)
    (hw : ∀ i ∈ face V z, ⟪w,i⟫ = 0) : w = 0 := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp (show 2 < (face V z).card from hz)
  have A := mem_face.mp ha
  have B := mem_face.mp hb
  have C := mem_face.mp hc
  exact rank_three (hv _ A.1) (hv _ B.1) (hv _ C.1) hab hac hbc A.2 B.2 C.2
    (hw _ ha) (hw _ hb) (hw _ hc)

theorem nodes_finite (hv : Unit V) : (nodes V).Finite := by
  apply Set.Finite.of_finite_image (f := face V)
  · exact V.powerset.finite_toSet.subset (by
      rintro _ ⟨z,hz,rfl⟩; exact mem_powerset.mpr (filter_subset ..))
  intro z hz w _ he
  apply sub_eq_zero.mp
  apply rigid hv hz
  intro a ha
  rw [inner_sub_left,(mem_face.mp ha).2,(mem_face.mp (he ▸ ha : a ∈ face V w)).2,sub_self]

def vertices (V : Finset Space) (t : ℝ) (hv : Unit V) :=
  ((nodes_finite hv).subset (show vertex V t ⊆ nodes V from fun _ h => h.1)).toFinset
theorem mem_vertices (hv : Unit V) :
    z ∈ vertices V t hv ↔ z ∈ nodes V ∧ Good V z ∧ t*‖z‖ < 1 :=
  Set.Finite.mem_toFinset _

def Feasible (T : Finset Space) (y w : Space) :=
  0 < ⟪y,w⟫ ∧ ∀ a ∈ T, ⟪w,a⟫ ≤ 0

theorem grow (hw : Feasible T y w) (hu : ⟪y,u⟫ = 0)
    (hk : ∀ a ∈ T, ⟪w,a⟫ = 0 → ⟪u,a⟫ = 0) (hp : ∃ a ∈ T, 0 < ⟪u,a⟫) :
    ∃ w', Feasible T y w' ∧ (T.filter fun a => ⟪w,a⟫ = 0) ⊂
      T.filter fun a => ⟪w',a⟫ = 0 := by
  let S := T.filter fun a => 0 < ⟪u,a⟫
  have hn : S.Nonempty := by obtain ⟨a,ha,h⟩ := hp;exact ⟨a,mem_filter.mpr ⟨ha,h⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image S (fun a => -⟪w,a⟫/⟪u,a⟫) hn
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  let r := -⟪w,a⟫/⟪u,a⟫
  have hr : 0 ≤ r := div_nonneg (neg_nonneg.mpr (hw.2 a ha)) ha'.le
  have he : ⟪w + r • u,a⟫ = 0 := by
    rw [inner_add_left,real_inner_smul_left,show r*⟪u,a⟫ = -⟪w,a⟫ from div_mul_cancel₀ _ ha'.ne']
    ring
  refine ⟨w+r • u,⟨by simpa [inner_add_right,real_inner_smul_right,hu] using hw.1,?_⟩,?_,?_⟩
  · intro b hb
    rw [inner_add_left,real_inner_smul_left]
    rcases le_or_gt ⟪u,b⟫ 0 with h|h
    · exact add_nonpos (hw.2 b hb) (mul_nonpos_of_nonneg_of_nonpos hr h)
    have hl : r*⟪u,b⟫ ≤ -⟪w,b⟫ := (le_div_iff₀ h).mp (hm b (mem_filter.mpr ⟨hb,h⟩))
    linarith
  · intro b hb
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨h₁,by rw [inner_add_left,real_inner_smul_left,h₂,hk _ h₁ h₂];ring⟩
  exact fun h => ha'.ne' (hk a ha (mem_filter.mp (h (mem_filter.mpr ⟨ha,he⟩))).2)

end Liu.Link.Bend

/-! ## TurnAscent — A double-contact direction increasing the linear functional at each interior vertex -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}


structure Out (V : Finset Space) (z a b w : Space) : Prop where
  left : a ∈ face V z
  right : b ∈ face V z
  ne : a ≠ b
  fst : ⟪w,a⟫ = 0
  snd : ⟪w,b⟫ = 0
  strict : ∀ c ∈ face V z, c ≠ a → c ≠ b → ⟪w,c⟫ < 0

theorem Out.swap (o : Out V z a b w) : Out V z b a w :=
  ⟨o.right,o.left,o.ne.symm,o.snd,o.fst,fun c hc h₁ h₂ => o.strict c hc h₂ h₁⟩

theorem out_of_two (hv : Unit V) (_hz : z ∈ nodes V)
    (ha : a ∈ face V z) (hb : b ∈ face V z) (hn : a ≠ b)
    (he : w ≠ 0) (h₁ : ⟪w,a⟫ = 0) (h₂ : ⟪w,b⟫ = 0)
    (h : ∀ c ∈ face V z, ⟪w,c⟫ ≤ 0) : Out V z a b w := by
  refine ⟨ha,hb,hn,h₁,h₂,fun c hc hca hcb => (h c hc).lt_of_ne ?_⟩
  have A := mem_face.mp ha
  have B := mem_face.mp hb
  have C := mem_face.mp hc
  exact fun h₃ => he (rank_three (hv _ A.1) (hv _ B.1) (hv _ C.1) hn hca.symm hcb.symm
    A.2 B.2 C.2 h₁ h₂ h₃)

theorem ascent (hv : Unit V) (hz : z ∈ nodes V) (hy : Good V y)
    (hzy : ‖z‖ < ‖y‖) : ∃ a b w, Out V z a b w ∧ 0 < ⟪y,w⟫ := by
  let T := face V z
  let M := T.powerset.filter fun S => ∃ w, Feasible T y w ∧ S = T.filter fun a => ⟪w,a⟫ = 0
  have hm (w) (hw : Feasible T y w) : (T.filter fun a => ⟪w,a⟫ = 0) ∈ M :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),w,hw,rfl⟩
  have h₀ : Feasible T y (y-z) := by
    constructor
    · rw [inner_sub_right,real_inner_self_eq_norm_sq]
      nlinarith [real_inner_le_norm y z,norm_nonneg z]
    intro c hc
    rw [inner_sub_left,(mem_face.mp hc).2]
    exact sub_nonpos.mpr (hy _ (mem_face.mp hc).1)
  obtain ⟨S,hS,hs⟩ := exists_max_image M Finset.card ⟨_,hm _ h₀⟩
  obtain ⟨w,hw,rfl⟩ := (mem_filter.mp hS).2
  by_cases h : 1 < (T.filter fun a => ⟪w,a⟫ = 0).card
  · obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp h
    obtain ⟨ha,h₁⟩ := mem_filter.mp ha
    obtain ⟨hb,h₂⟩ := mem_filter.mp hb
    have he : w ≠ 0 := fun he => by simpa [he] using hw.1
    exact ⟨a,b,w,out_of_two hv hz ha hb hn he h₁ h₂ hw.2,hw.1⟩
  obtain ⟨a,ha⟩ := card_le_one_iff_subset_singleton.mp (not_lt.mp h)
  obtain ⟨u,hu,hu',h₁⟩ := perp y a
  have hk (c) (hc : c ∈ T) (he : ⟪w,c⟫ = 0) : ⟪u,c⟫ = 0 := by
    rwa [mem_singleton.mp (ha (mem_filter.mpr ⟨hc,he⟩))]
  have hx : ∃ c ∈ T, ⟪u,c⟫ ≠ 0 := by
    by_contra! h';exact hu (rigid hv hz h')
  obtain ⟨c,hc,hne⟩ := hx
  have H : ∃ w', Feasible T y w' ∧ (T.filter fun a => ⟪w,a⟫ = 0) ⊂
      T.filter fun a => ⟪w',a⟫ = 0 := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact grow (u := -u) hw (by rw [inner_neg_right,real_inner_comm u y,hu',neg_zero])
        (fun i hi hi' => by rw [inner_neg_left,hk i hi hi',neg_zero])
        ⟨c,hc,by rw [inner_neg_left];exact neg_pos.mpr hl⟩
    exact grow hw ((real_inner_comm u y).trans hu') hk ⟨c,hc,hl⟩
  obtain ⟨w',hw',hl⟩ := H
  exact False.elim ((card_lt_card hl).not_ge (hs _ (hm _ hw')))

theorem on_line (ha : ⟪z,a⟫ = 1) (hb : ⟪z,b⟫ = 1) (hn : a ≠ b)
    (hw : w ≠ 0) (h₁ : ⟪w,a⟫ = 0) (h₂ : ⟪w,b⟫ = 0)
    (hu : ⟪u,a⟫ = 0) (hu' : ⟪u,b⟫ = 0) : ∃ i : ℝ, i • w = u := by
  have he : u ∈ (Submodule.span ℝ ({a,b} : Set Space))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro p hp
    obtain ⟨i,j,rfl⟩ := Submodule.mem_span_pair.mp hp
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hu,hu'];ring
  rw [pair_plane ha hb hn hw h₁ h₂,Submodule.orthogonal_orthogonal] at he
  exact Submodule.mem_span_singleton.mp he

end Liu.Link.Bend

/-! ## TurnEdge — Orientation of strict double-contact and removable edges -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}


abbrev Dart := Space × Space

def Side (V : Finset Space) (t : ℝ) (a b : Space) :=
  a ≠ b ∧ ∃ z, Good V z ∧ t*‖z‖ < 1 ∧ face V z = {a,b}
def edges (V : Finset Space) (t : ℝ) := (V ×ˢ V).filter fun i => Side V t i.1 i.2
theorem mem_edges {p : Dart} : p ∈ edges V t ↔ Side V t p.1 p.2 := by
  rw [edges,mem_filter,and_iff_right_of_imp]
  rintro ⟨_,z,_,_,he⟩
  exact mem_product.mpr ⟨(mem_face.mp (show p.1 ∈ face V z by rw [he];simp)).1,
    (mem_face.mp (show p.2 ∈ face V z by rw [he];simp)).1⟩

theorem flip {p : Dart} (hp : p ∈ edges V t) : p.swap ∈ edges V t := by
  obtain ⟨hn,z,hz,ht,he⟩ := mem_edges.mp hp
  exact mem_edges.mpr ⟨hn.symm,z,hz,ht,he.trans (pair_comm ..)⟩

theorem third (hz : z ∈ nodes V) (a b : Space) : ∃ c ∈ face V z, c ≠ a ∧ c ≠ b := by
  by_contra! h
  have hs : face V z ⊆ {a,b} := fun c hc => mem_insert.mpr (or_iff_not_imp_left.mpr
    fun h' => mem_singleton.mpr (h c hc h'))
  exact (show 2 < (face V z).card from hz).not_ge ((card_le_card hs).trans card_le_two)

theorem Out.link (o : Out V z a b w) (hg : Good V z) (ht : t*‖z‖ < 1) :
    (a,b) ∈ edges V t := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, t*‖z+r • w‖ < 1 :=
    mem_nhdsWithin_of_mem_nhds <| (isOpen_lt (f := fun r : ℝ => t*‖z+r • w‖) (by fun_prop) (g := fun _ => (1:ℝ)) continuous_const).mem_nhds
      (by simpa using ht : t*‖z+(0:ℝ) • w‖ < 1)
  have h' : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ c ∈ V, c ≠ a → c ≠ b → ⟪z+r • w,c⟫ < 1 := by
    apply (eventually_all_finset _).mpr
    intro c hc
    rcases (hg c hc).eq_or_lt with he|he
    · filter_upwards [self_mem_nhdsWithin] with r hr h₁ h₂
      rw [inner_add_left,real_inner_smul_left,he]
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hr (o.strict c
        (mem_face.mpr ⟨hc,he⟩) h₁ h₂))
    have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, ⟪z+r • w,c⟫ < 1 :=
      mem_nhdsWithin_of_mem_nhds <| (isOpen_lt (f := fun r : ℝ => ⟪z+r • w,c⟫) (by fun_prop) (g := fun _ => (1:ℝ)) continuous_const).mem_nhds
        (by simpa using he : ⟪z+(0:ℝ) • w,c⟫ < 1)
    exact hp.mono fun _ hc _ _ => hc
  obtain ⟨r,hr,hh⟩ := (h.and h').exists
  have hl : ⟪z+r • w,a⟫ = 1 := by
    rw [inner_add_left,real_inner_smul_left,(mem_face.mp o.left).2,o.fst];ring
  have hd : ⟪z+r • w,b⟫ = 1 := by
    rw [inner_add_left,real_inner_smul_left,(mem_face.mp o.right).2,o.snd];ring
  refine mem_edges.mpr ⟨o.ne,z+r • w,?_,hr,?_⟩
  · intro c hc
    by_cases ha : c = a
    · rw [ha,hl]
    by_cases hb : c = b
    · rw [hb,hd]
    exact (hh c hc ha hb).le
  ext c;rw [mem_face,mem_insert,mem_singleton]
  constructor
  · exact fun h => or_iff_not_imp_left.mpr fun ha => by_contra fun hb =>
      (hh c h.1 ha hb).ne h.2
  rintro (rfl|rfl)
  · exact ⟨(mem_face.mp o.left).1,hl⟩
  exact ⟨(mem_face.mp o.right).1,hd⟩

theorem Out.higher (o : Out V z a b w) (hz : z ∈ nodes V) (hy : 0 < ⟪y,w⟫)
    (hg : Good V x) (hx : x ≠ z) (ha : a ∈ face V x) (hb : b ∈ face V x) :
    ⟪y,z⟫ < ⟪y,x⟫ := by
  have hw : w ≠ 0 := fun h => by simp [h] at hy
  obtain ⟨i,hi⟩ := on_line (u := x-z) (mem_face.mp o.left).2 (mem_face.mp o.right).2 o.ne
    hw o.fst o.snd (by rw [inner_sub_left,(mem_face.mp ha).2,(mem_face.mp o.left).2,sub_self])
    (by rw [inner_sub_left,(mem_face.mp hb).2,(mem_face.mp o.right).2,sub_self])
  obtain ⟨c,hc,h₁,h₂⟩ := third hz a b
  have hp : 0 < i := by
    have hn : i ≠ 0 := fun h => hx (sub_eq_zero.mp (by rw [← hi,h,zero_smul]))
    have hh : i*⟪w,c⟫ ≤ 0 := by
      rw [← real_inner_smul_left,hi,inner_sub_left,(mem_face.mp hc).2]
      exact sub_nonpos.mpr (hg _ (mem_face.mp hc).1)
    exact lt_of_not_ge fun h => hh.not_gt (mul_pos_of_neg_of_neg (h.lt_of_ne hn)
      (o.strict c hc h₁ h₂))
  rw [← sub_pos,← inner_sub_right,← hi,real_inner_smul_right];exact mul_pos hp hy

end Liu.Link.Bend

/-! ## TurnColor — Closed cover by maximizers and edge deletion at multiple vertices -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}


def Win (T : Finset Space) (x a : Space) := a ∈ T ∧ ∀ b ∈ T, ⟪x,b⟫ ≤ ⟪x,a⟫
variable {C : Space → Space}

theorem own (hv : Unit T) (ha : a ∈ T) : Win T a a := by
  refine ⟨ha,fun b hb => ?_⟩
  rw [real_inner_self_eq_norm_sq,hv _ ha,one_pow]
  by_cases h : a = b
  · rw [← h,real_inner_self_eq_norm_sq,hv _ ha,one_pow]
  exact (gap (hv _ ha) (hv _ hb) h).le

theorem closed_wins (T : Finset Space) (P : Space → Prop) :
    IsClosed {x | ∃ i, Win T x i ∧ P i} := by
  have e : {x | ∃ i, Win T x i ∧ P i} =
      ⋃ i ∈ (↑(T.filter P) : Set Space), ⋂ j ∈ (↑T : Set Space), {x | ⟪x,j⟫ ≤ ⟪x,i⟫} := by
    ext x
    simp [Win,and_assoc,and_comm]
  rw [e]
  apply (finite_toSet _).isClosed_biUnion
  exact fun i _ => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)

theorem one_color {S : Set Space} (hS : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S)
    (ha : Win T x a) (hb : Win T y b)
    (h : ∀ d ∈ S, ∀ i j, Win T d i → Win T d j → C i = C j) : C a = C b := by
  by_contra hn
  have hs : S ⊆ {d | ∃ i, Win T d i ∧ C a = C i} ∪ {d | ∃ i, Win T d i ∧ C a ≠ C i} := by
    intro d _
    obtain ⟨i,hi⟩ := T.exists_max_image (fun i => ⟪d,i⟫) ⟨a,ha.1⟩
    by_cases he : C a = C i
    · exact Or.inl ⟨i,hi,he⟩
    exact Or.inr ⟨i,hi,he⟩
  obtain ⟨d,hd,⟨i,hi,ei⟩,j,hj,ej⟩ := isPreconnected_closed_iff.mp hS _ _
    (closed_wins T _) (closed_wins T _) hs ⟨x,hx,a,ha,rfl⟩ ⟨y,hy,b,hb,hn⟩
  exact ej (ei.trans (h d hd i j hi hj))

def Pass (V : Finset Space) (z a b : Space) (C : Space → Space) :=
  ∀ i j u, Out V z i j u → (i ≠ a ∨ j ≠ b) → (i ≠ b ∨ j ≠ a) → C i = C j

theorem along (hv : Unit V) (hz : z ∈ nodes V) (o : Out V z a b w)
    (hc : Pass V z a b C) (hx : Win (face V z) x c)
    (hle : ⟪x,b⟫ ≤ ⟪x,a⟫) (ht : ¬ (Win (face V z) x a ∧ Win (face V z) x b)) :
    C a = C c := by
  have hu : Unit (face V z) := fun i hi => hv _ (mem_face.mp hi).1
  apply one_color (convex_segment (𝕜 := ℝ) a x).isPreconnected (left_mem_segment ..)
    (right_mem_segment ..) (own hu o.left) hx
  intro d hd i j hi hj
  have hn : ¬ (Win (face V z) d a ∧ Win (face V z) d b) := by
    obtain ⟨k,l,hk,hl,he,rfl⟩ := hd
    rcases hk.eq_or_lt with hk|hk
    · have hl' : l = 1 := by linarith
      simpa [← hk,hl'] using ht
    intro h
    have hh := h.2.2 a o.left
    rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      hu _ o.left,one_pow] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hle hl,
      mul_lt_mul_of_pos_left (gap (hu _ o.left) (hu _ o.right) o.ne) hk]
  by_cases hij : i = j
  · rw [hij]
  let u := d-⟪d,i⟫ • z
  have e : ∀ j ∈ face V z, ⟪u,j⟫ = ⟪d,j⟫-⟪d,i⟫ := by
    intro j h
    unfold u;rw [inner_sub_left,real_inner_smul_left,(mem_face.mp h).2,mul_one]
  have hne : u ≠ 0 := by
    intro h
    have hall : ∀ j ∈ face V z, Win (face V z) d j := by
      intro j hj
      have h' := e _ hj
      rw [h,inner_zero_left] at h'
      exact ⟨hj,fun l hl => (hi.2 l hl).trans (sub_eq_zero.mp h'.symm).ge⟩
    exact hn ⟨hall _ o.left,hall _ o.right⟩
  refine hc i j u (out_of_two hv hz hi.1 hj.1 hij hne ((e i hi.1).trans (sub_self _))
    ((e j hj.1).trans (sub_eq_zero.mpr ((hi.2 j hj.1).antisymm (hj.2 i hi.1))))
    (fun l hl => (e l hl).trans_le (sub_nonpos.mpr (hi.2 l hl)))) ?_ ?_
  · by_contra! h; exact hn ⟨h.1 ▸ hi,h.2 ▸ hj⟩
  by_contra! h; exact hn ⟨h.2 ▸ hj,h.1 ▸ hi⟩


theorem pass_all (hv : Unit V) (hz : z ∈ nodes V) (o : Out V z a b w)
    (hc : Pass V z a b C) : ∀ i ∈ face V z, C i = C a := by
  have hu : Unit (face V z) := fun i hi => hv _ (mem_face.mp hi).1
  have hc' : Pass V z b a C := fun i j u h h₁ h₂ => hc i j u h h₂ h₁
  obtain ⟨l,hl,h₁,h₂⟩ := third hz a b
  obtain ⟨j,hj⟩ := (face V z).exists_max_image (fun i => ⟪-w,i⟫) ⟨l,hl⟩
  have he : ⟪-w,b⟫ = ⟪-w,a⟫ := by rw [inner_neg_left,inner_neg_left,o.fst,o.snd]
  have hw : ¬ Win (face V z) (-w) a := by
    intro h
    have hh := h.2 l hl
    rw [inner_neg_left,inner_neg_left,o.fst] at hh
    linarith [o.strict l hl h₁ h₂]
  have hab := (along hv hz o hc hj he.le (fun h => hw h.1)).trans
    (along hv hz o.swap hc' hj he.ge (fun h => hw h.2)).symm
  intro i hi
  have hn : ¬ (Win (face V z) i a ∧ Win (face V z) i b) := by
    rintro ⟨h,h'⟩
    have eq : ∀ c ∈ face V z, Win (face V z) i c → i = c := by
      intro c hch hwin
      by_contra hn
      have hh := hwin.2 i hi
      rw [real_inner_self_eq_norm_sq,hu _ hi,one_pow] at hh
      exact (gap (hu _ hi) (hu _ hch) hn).not_ge hh
    exact o.ne ((eq a o.left h).symm.trans (eq b o.right h'))
  rcases le_total ⟪i,b⟫ ⟪i,a⟫ with h|h
  · exact (along hv hz o hc (own hu hi) h hn).symm
  exact (hab.trans (along hv hz o.swap hc' (own hu hi) h (fun h => hn h.symm))).symm

end Liu.Link.Bend

/-! ## TurnForest — Forest bound for symmetric edge sets and distinct deleted edges -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}


theorem forest (V : Finset Space) (E : Finset Dart) (hn : ∀ p ∈ E, p.1 ≠ p.2)
    (hs : ∀ p ∈ E, p.swap ∈ E) :
    ∃ C : Space → Space, (∀ p ∈ E, C p.1 = C p.2) ∧ 2*V.card ≤ E.card + 2*(V.image C).card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with h|⟨p,hp⟩
    · exact ⟨id,by simp [h]⟩
    have hne : p.swap ≠ p := fun h => hn p hp (congrArg Prod.snd h)
    let F := (E.erase p).erase p.swap
    have hf : F ⊆ E := (erase_subset ..).trans (erase_subset ..)
    have hcard : F.card + 2 = E.card := by
      have h := card_erase_add_one (mem_erase.mpr ⟨hne,hs p hp⟩)
      have h₁ := card_erase_add_one hp
      unfold F;omega
    have he : ∀ q ∈ F, q.swap ∈ F := by
      intro q hq
      obtain ⟨h₁,h₂,h₃⟩ := (show q ≠ p.swap ∧ q ≠ p ∧ q ∈ E from by
        simpa [F,mem_erase] using hq)
      exact mem_erase.mpr ⟨fun h => h₂ (Prod.swap_injective h),
        mem_erase.mpr ⟨fun h => h₁ (by simpa using congrArg Prod.swap h),hs _ h₃⟩⟩
    obtain ⟨C,hC,hl⟩ := ih F (ssubset_iff_of_subset hf |>.mpr (by
      exact ⟨p,hp,by simp [F]⟩)) (fun q hq => hn q (hf hq)) he
    let f := fun x => if x = C p.1 then C p.2 else x
    have h : f (C p.1) = f (C p.2) := by simp [f]
    refine ⟨f ∘ C,?_,?_⟩
    · intro q hq
      by_cases h₁ : q = p
      · rw [h₁];exact h
      by_cases h₂ : q = p.swap
      · rw [h₂];exact h.symm
      exact congrArg f (hC q (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hq⟩⟩))
    have sub : V.image C ⊆ insert (C p.1) (V.image (f ∘ C)) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [mem_insert]
      exact or_iff_not_imp_left.mpr fun h => mem_image.mpr ⟨i,hi,ite_eq_right h⟩
    have hh := (card_le_card sub).trans (card_insert_le ..)
    omega

def Chosen (V : Finset Space) (y z : Space) (p : Dart) :=
  ∃ w, Out V z p.1 p.2 w ∧ 0 < ⟪y,w⟫

theorem Chosen.swap {p : Dart} (h : Chosen V y z p) : Chosen V y z p.swap := by
  obtain ⟨w,o,hw⟩ := h;exact ⟨w,o.swap,hw⟩

theorem Chosen.unique {p : Dart} (h : Chosen V y z p) (h' : Chosen V y x p)
    (hz : z ∈ nodes V) (hx : x ∈ nodes V) (gz : Good V z) (gx : Good V x) : x = z := by
  obtain ⟨w,o,hw⟩ := h
  obtain ⟨u,q,hu⟩ := h'
  by_contra h
  exact (o.higher hz hw gx h q.left q.right).not_ge
    (q.higher hx hu gz (Ne.symm h) o.left o.right).le

def kill (j : Space → Dart) (z : Space) : Finset Dart := {j z,(j z).swap}
theorem killed {j : Space → Dart} {p : Dart} (h : Chosen V y z (j z))
    (hp : p ∈ kill j z) : Chosen V y z p := by
  rcases mem_insert.mp hp with rfl|hp
  · exact h
  rw [mem_singleton.mp hp];exact h.swap

end Liu.Link.Bend

/-! ## TurnDelete — Restoring deleted edges in order of linear height -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}


def MonoFace (V : Finset Space) (C : Space → Space) (z : Space) :=
  ∀ i ∈ face V z, ∀ j ∈ face V z, C i = C j

theorem restore (hv : Unit V) (j : Space → Dart)
    (hj : ∀ z ∈ vertices V t hv, Chosen V y z (j z)) (C : Space → Space)
    (hc : ∀ p ∈ edges V t \ (vertices V t hv).biUnion (kill j), C p.1 = C p.2) :
    ∀ z ∈ vertices V t hv, MonoFace V C z := by
  let T := vertices V t hv
  let F := T.filter (fun x => ¬ MonoFace V C x)
  by_contra! bad
  obtain ⟨x,hx,hb⟩ := bad
  obtain ⟨z,hz,hm⟩ := F.exists_min_image (fun z => ⟪y,z⟫) ⟨x,mem_filter.mpr ⟨hx,hb⟩⟩
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂,h₃⟩ := (mem_vertices hv).mp hz
  obtain ⟨w,o,_⟩ := hj z hz
  have pass : Pass V z (j z).1 (j z).2 C := by
    intro a b u q ha hb
    by_cases h : (a,b) ∈ T.biUnion (kill j)
    · obtain ⟨l,hl,hk⟩ := mem_biUnion.mp h
      have he : z ≠ l := by
        rintro rfl
        rcases mem_insert.mp hk with e|e
        · exact (not_or.mpr ⟨not_not.mpr (congrArg Prod.fst e),
            not_not.mpr (congrArg Prod.snd e)⟩) ha
        rw [mem_singleton] at e
        exact (not_or.mpr ⟨not_not.mpr (congrArg Prod.fst e),
          not_not.mpr (congrArg Prod.snd e)⟩) hb
      obtain ⟨v,p,hy⟩ := killed (hj l hl) hk
      have lt := p.higher ((mem_vertices hv).mp hl).1 hy h₂ he q.left q.right
      have hml : MonoFace V C l := by
        by_contra hn';exact lt.not_ge (hm _ (mem_filter.mpr ⟨hl,hn'⟩))
      exact hml _ p.left _ p.right
    exact hc _ (mem_sdiff.mpr ⟨q.link h₂ h₃,h⟩)
  have h := pass_all hv h₁ o pass
  exact hn (fun a ha b hb => (h _ ha).trans (h _ hb).symm)

theorem delete_card (hv : Unit V) (j : Space → Dart)
    (hj : ∀ z ∈ vertices V t hv, Chosen V y z (j z)) :
    ((vertices V t hv).biUnion (kill j)).card = 2*(vertices V t hv).card := by
  have hd : (↑(vertices V t hv) : Set Space).PairwiseDisjoint (kill j) := by
    intro z hz x hx hn
    rw [Function.onFun,Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨hz₁,hz₂,_⟩ := (mem_vertices hv).mp hz
    obtain ⟨hx₁,hx₂,_⟩ := (mem_vertices hv).mp hx
    exact hn ((killed (hj x hx) hp').unique (killed (hj z hz) hp) hx₁ hz₁ hx₂ hz₂)
  rw [card_biUnion hd]
  calc
    _ = ∑ _z ∈ vertices V t hv, 2 := by
        apply sum_congr rfl
        intro z hz
        obtain ⟨w,h,_⟩ := hj z hz
        exact card_pair (fun e => h.ne (congrArg Prod.fst e))
    _ = _ := by simp [mul_comm]

theorem color_bound (hv : Unit V) (hy : Good V y) (ht : 0 < t) (he : 1 ≤ t*‖y‖) :
    ∃ C : Space → Space, (∀ z, Good V z → t*‖z‖ < 1 → MonoFace V C z) ∧
      2*V.card + 2*(vertices V t hv).card ≤ (edges V t).card + 2*(V.image C).card := by
  have h : ∀ z ∈ vertices V t hv, ∃ p : Dart, Chosen V y z p := by
    intro z hz
    obtain ⟨h₁,_,h₂⟩ := (mem_vertices hv).mp hz
    obtain ⟨a,b,w,ho,hw⟩ := ascent hv h₁ hy (lt_of_mul_lt_mul_left (h₂.trans_le he) ht.le)
    exact ⟨(a,b),w,ho,hw⟩
  choose! j hj using h
  let T := vertices V t hv
  let R := T.biUnion (kill j)
  have sub : R ⊆ edges V t := by
    intro p hp
    obtain ⟨z,hz,hk⟩ := mem_biUnion.mp hp
    obtain ⟨_,h₁,h₂⟩ := (mem_vertices hv).mp hz
    obtain ⟨w,ho,_⟩ := killed (hj z hz) hk
    exact ho.link h₁ h₂
  have hs : ∀ p ∈ R, p.swap ∈ R := by
    intro p hp
    obtain ⟨z,hz,hk⟩ := mem_biUnion.mp hp
    refine mem_biUnion.mpr ⟨z,hz,?_⟩
    rcases mem_insert.mp hk with rfl|hk
    · simp [kill]
    simp [kill,mem_singleton.mp hk]
  obtain ⟨C,hc,hc'⟩ := forest V (edges V t \ R)
    (fun _ hp => (mem_edges.mp (mem_sdiff.mp hp).1).1) (by
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
      exact mem_sdiff.mpr ⟨flip h₁,fun h => h₂ (by simpa using hs _ h)⟩)
  have hm := restore hv j hj C hc
  refine ⟨C,?_,?_⟩
  · intro z hg hz a ha b hb
    by_cases hn : z ∈ nodes V
    · exact hm _ ((mem_vertices hv).mpr ⟨hn,hg,hz⟩) _ ha _ hb
    by_cases he : a = b
    · rw [he]
    by_cases h : (a,b) ∈ R
    · obtain ⟨x,hx,hk⟩ := mem_biUnion.mp h
      obtain ⟨u,o,_⟩ := killed (hj x hx) hk
      exact hm _ hx _ o.left _ o.right
    have heq : face V z = {a,b} := by
      symm;refine eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) ?_
      rw [card_pair he]
      change ¬ 3 ≤ (face V z).card at hn
      omega
    exact hc (a,b) (mem_sdiff.mpr ⟨mem_edges.mpr ⟨he,z,hg,hz,heq⟩,h⟩)
  have h₁ := card_sdiff_add_card_eq_card sub
  have h₂ : R.card = 2*(vertices V t hv).card := delete_card hv j hj
  omega

end Liu.Link.Bend

/-! ## TurnEuler — Euler bound using actual components of the cap union -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}


open Flux Oler.Local
variable {C : Space → Space}

theorem same_part (hv : Unit V) (ht : 0 < t) (hs : t < cos s)
    (hC : ∀ z, Good V z → t*‖z‖ < 1 → MonoFace V C z)
    (ha : a ∈ V) (hb : b ∈ V) (he : part V s a = part V s b) : C a = C b := by
  have hp : 0 < cos s := ht.trans hs
  have hx := part_disk ha (hv _ ha) hp (disk_center (hv _ ha) s)
  have hy := part_disk hb (hv _ hb) hp (disk_center (hv _ hb) s)
  rw [← he] at hy
  refine one_color isPreconnected_connectedComponentIn hx hy (own hv ha) (own hv hb) ?_
  intro x hx i j hi hj
  obtain ⟨hu,p,hp,hp'⟩ := connectedComponentIn_subset _ _ hx
  have hh := hs.trans_le (hp'.trans (hi.2 _ hp))
  have hn := ht.trans hh
  specialize hC (⟪x,i⟫⁻¹ • x)
  have h₁ : Good V (⟪x,i⟫⁻¹ • x) := by
    intro c hc;rw [real_inner_smul_left,inv_mul_le_iff₀ hn,mul_one]
    exact hi.2 _ hc
  have h₂ : t * ‖⟪x,i⟫⁻¹ • x‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),unit_norm hu,
      mul_one,mul_inv_lt_iff₀ hn,one_mul];exact hh
  exact hC h₁ h₂ _ (mem_face.mpr ⟨hi.1,by rw [real_inner_smul_left,inv_mul_cancel₀ hn.ne']⟩)
    _ (mem_face.mpr ⟨hj.1,by rw [real_inner_smul_left,(hi.2 _ hj.1).antisymm (hj.2 _ hi.1),
      inv_mul_cancel₀ hn.ne']⟩)

theorem euler (hv : Unit V) (ht : 0 < t) (hs : t < cos s)
    (hy : Good V y) (he : 1 ≤ t*‖y‖) :
    2*V.card + 2*(vertices V t hv).card ≤ (edges V t).card + 2*(pieces V s).card := by
  obtain ⟨C,hC,h⟩ := color_bound hv hy ht he
  let f := Function.invFunOn (part V s) (↑V : Set Space)
  have hh : (V.image C).card ≤ (pieces V s).card := by
    apply card_le_card_of_surjOn (C ∘ f)
    intro c hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    have hm : part V s i ∈ part V s '' (↑V : Set Space) := ⟨i,hi,rfl⟩
    exact ⟨part V s i,mem_image_of_mem _ hi,same_part hv ht hs hC
      (Function.invFunOn_mem hm) hi (Function.invFunOn_eq hm)⟩
  omega

theorem incomplete (hv : Unit V) (ht : 0 < cos r) (hs : cos r < cos s)
    (hn : caps V r ≠ unit) :
    2*V.card + 2*(vertices V (cos r) hv).card ≤
      (edges V (cos r)).card + 2*(pieces V s).card := by
  have hh : ¬ unit ⊆ caps V r := fun h => hn (Set.Subset.antisymm (fun _ hu => hu.1) h)
  obtain ⟨u,hu,he⟩ := Set.not_subset.mp hh
  apply euler hv ht hs (y := (cos r)⁻¹ • u)
  · intro a ha
    rw [real_inner_smul_left,inv_mul_le_iff₀ ht,mul_one]
    exact le_of_not_ge (fun h => he ⟨hu,a,ha,h⟩)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),unit_norm hu,
    mul_one,mul_inv_cancel₀ ht.ne']

end Liu.Link.Bend

/-! ## TurnLoss — Partitioning caps by maximal inner product with null tie sets -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob


theorem untied (h : a ≠ b) : ∀ᵐ u ∂angular, ⟪u,a⟫ ≠ ⟪u,b⟫ := by
  have hn : ‖direction (a-b)‖ = 1 := unit_norm (unit_mem (sub_ne_zero.mpr h))
  filter_upwards [Polar.nontie hn] with u hu he
  exact hu (by rw [direction,real_inner_smul_right,inner_sub_right,he,sub_self,mul_zero])

def slope (a b : Space) := (1-⟪a,b⟫)⁻¹ • (b-a)
@[simp] theorem slope_self (a : Space) : slope a a = 0 := by simp [slope]
theorem slope_inj (hv : Unit V) (ha : a ∈ V) : Set.InjOn (slope a) (↑V : Set Space) := by
  have hh : ∀ b ∈ V, ‖slope a b‖^2 = 2*(1-⟪a,b⟫)⁻¹ := by
    intro b hb
    by_cases he : a = b
    · rw [← he];simp [hv _ ha]
    have hl := sub_pos.mpr (gap (hv _ ha) (hv _ hb) he)
    rw [slope,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_sub_sq_real,
      hv _ ha,hv _ hb,real_inner_comm a b]
    field_simp;ring
  intro b hb c hc he
  have hi : (1-⟪a,b⟫)⁻¹ = (1-⟪a,c⟫)⁻¹ := by
    have e := hh b hb
    rw [he,hh c hc] at e;linarith
  by_cases hn : a = b
  · have h : a = c := by
      by_contra h
      have h' := gap (hv _ ha) (hv _ hc) h
      rw [← hn,real_inner_self_eq_norm_sq,hv _ ha,one_pow,sub_self,inv_zero] at hi
      exact (inv_pos.mpr (sub_pos.mpr h')).ne hi
    exact hn.symm.trans h
  have hp := inv_pos.mpr (sub_pos.mpr (gap (hv _ ha) (hv _ hb) hn))
  unfold slope at he
  rw [← hi] at he
  exact sub_left_inj.mp (smul_right_injective _ hp.ne' he)

def loss (V : Finset Space) (a b : Space) (r : ℝ) :=
  disk a r ∩ {u : Space | ∀ c ∈ V, ⟪u,slope a c⟫ ≤ ⟪u,slope a b⟫}

theorem loss_meas (V : Finset Space) (a b : Space) (r : ℝ) :
    MeasurableSet (loss V a b r) := by
  unfold loss
  apply (disk_closed ..).measurableSet.inter
  simp only [Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)).measurableSet

theorem loss_sum (hv : Unit V) (ha : a ∈ V) (r : ℝ) :
    ∑ b ∈ V, angular.real (loss V a b r) = angular.real (disk a r) := by
  have h : disk a r = ⋃ b ∈ V, loss V a b r := by
    ext u
    simp only [Set.mem_iUnion,loss,Set.mem_inter_iff,Set.mem_ofPred_eq]
    constructor
    · intro hu
      obtain ⟨b,hb,hm⟩ := V.exists_max_image (fun c => ⟪u,slope a c⟫) ⟨a,ha⟩
      exact ⟨b,hb,hu,hm⟩
    rintro ⟨_,_,h,_⟩;exact h
  rw [h,measureReal_biUnion_finset₀ _ (fun _ _ => (loss_meas ..).nullMeasurableSet)]
  intro b hb c hc hbc
  have hn := untied (fun h => hbc (slope_inj hv ha hb hc h))
  apply measure_mono_null _ (ae_iff.mp hn)
  exact fun u hu => not_not.mpr ((hu.2.2 _ hb).antisymm (hu.1.2 _ hc))

theorem dot_le (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (he : a ≠ b) :
    ⟪u,slope a b⟫ ≤ l ↔ ⟪u+l • a,b⟫ ≤ ⟪u,a⟫ + l := by
  rw [slope,real_inner_smul_right,inner_sub_right,inner_add_left,real_inner_smul_left,
    inv_mul_le_iff₀ (sub_pos.mpr (gap ha hb he))]
  constructor <;> intro h <;> linarith

theorem dot_eq (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (he : a ≠ b) :
    ⟪u,slope a b⟫ = l ↔ ⟪u+l • a,b⟫ = ⟪u,a⟫ + l := by
  rw [slope,real_inner_smul_right,inner_sub_right,inner_add_left,real_inner_smul_left,
    inv_mul_eq_div,div_eq_iff (sub_pos.mpr (gap ha hb he)).ne']
  constructor <;> intro h <;> linarith

theorem diagonal (hv : Unit V) (ha : a ∈ V) :
    u ∈ loss V a a r ↔ u ∈ disk a r ∧ Win V u a := by
  have h : ∀ b ∈ V, ⟪u,slope a b⟫ ≤ ⟪u,slope a a⟫ ↔ ⟪u,b⟫ ≤ ⟪u,a⟫ := by
    intro b hb
    by_cases he : a = b
    · simp [he]
    rw [slope_self,inner_zero_right,dot_le (hv _ ha) (hv _ hb) he,zero_smul,add_zero,add_zero]
  exact and_congr_right fun _ => ⟨fun g => ⟨ha,fun b hb => (h _ hb).mp (g _ hb)⟩,
    fun g b hb => (h _ hb).mpr (g.2 _ hb)⟩

theorem union_sum (hv : Unit V) (r : ℝ) :
    angular.real (caps V r) = ∑ a ∈ V, angular.real (loss V a a r) := by
  have h : caps V r = ⋃ a ∈ V, loss V a a r := by
    ext u
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hu,b,hb,h⟩
      obtain ⟨a,ha,hm⟩ := V.exists_max_image (fun c => ⟪u,c⟫) ⟨b,hb⟩
      exact ⟨a,ha,(diagonal hv ha).mpr ⟨⟨hu,h.trans (hm _ hb)⟩,ha,hm⟩⟩
    rintro ⟨a,ha,h⟩;exact disk_in_caps ha _ h.1
  rw [h,measureReal_biUnion_finset₀ _ (fun _ _ => (loss_meas ..).nullMeasurableSet)]
  intro a ha b hb hn
  apply measure_mono_null _ (ae_iff.mp (untied hn))
  exact fun u hu => not_not.mpr
    ((((diagonal hv hb).mp hu.2).2.2 _ ha).antisymm (((diagonal hv ha).mp hu.1).2.2 _ hb))

end Liu.Link.Bend

/-! ## TurnPieces — Exact area of a cap union by deducting oriented edge losses from the sum of cap areas -/
namespace Liu.Link.Bend
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c e f n u v w x y z : Space} {V T : Finset Space}
  {s m t k l h d r : ℝ}

open Flux Oler.Local
local instance : IsProbabilityMeasure angular := angular_prob


def liftPt (a u : Space) (l : ℝ) := (⟪u,a⟫+l)⁻¹ • (u+l • a)

theorem lift_left (ha : ‖a‖ = 1) (hp : 0 < ⟪u,a⟫ + l) : ⟪liftPt a u l,a⟫ = 1 := by
  rw [liftPt,real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    ha,one_pow,mul_one,inv_mul_cancel₀ hp.ne']

theorem lift_right (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hn : a ≠ b) (hp : 0 < ⟪u,a⟫ + l) :
    ⟪liftPt a u l,b⟫ = 1 ↔ ⟪u,slope a b⟫ = l := by
  rw [liftPt,real_inner_smul_left,inv_mul_eq_div,div_eq_iff hp.ne',one_mul,dot_eq ha hb hn]

theorem lift_good (hv : Unit V) (ha : a ∈ V) (hl : 0 ≤ l) (hp : 0 < ⟪u,a⟫ + l) :
    Good V (liftPt a u l) ↔ ∀ c ∈ V, ⟪u,slope a c⟫ ≤ l := by
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  by_cases hn : a = c
  · rw [← hn,lift_left (hv _ ha) hp,slope_self,inner_zero_right]
    simp [hl]
  rw [liftPt,real_inner_smul_left,inv_mul_le_iff₀ hp,mul_one,dot_le (hv _ ha) (hv _ hc) hn]

theorem loss_off (hv : Unit V) (ht : 0 < cos r) (ht' : cos r < 1)
    (ha : a ∈ V) (hb : b ∈ V) (hn : a ≠ b) (he : (a,b) ∉ edges V (cos r)) :
    angular.real (loss V a b r) = 0 := by
  have hh : ∀ᵐ u ∂angular, ∀ c ∈ V.erase b, ⟪u,slope a c⟫ ≠ ⟪u,slope a b⟫ := by
    apply (eventually_all_finset _).mpr
    intro c hc
    obtain ⟨hne,hmem⟩ := mem_erase.mp hc
    exact untied (fun h => hne (slope_inj hv ha hmem hb h))
  suffices h : ∀ᵐ u ∂angular, u ∉ loss V a b r by
    rw [ae_iff] at h
    simp only [not_not,Set.ofPred_mem_eq] at h
    simp [measureReal_def,h]
  filter_upwards [hh] with u h hu
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hu
  let l := ⟪u,slope a b⟫
  have hl : 0 < l := by
    have h' := (h₃ a ha).lt_of_ne (h _ (mem_erase.mpr ⟨hn,ha⟩))
    rwa [slope_self,inner_zero_right] at h'
  have hp := add_pos (ht.trans_le h₂) hl
  apply he
  refine mem_edges.mpr ⟨hn,liftPt a u l,(lift_good hv ha hl.le hp).mpr h₃,?_,?_⟩
  · rw [liftPt,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← mul_assoc,
      mul_comm (cos r),mul_assoc,inv_mul_lt_iff₀ hp,mul_one]
    have h' := norm_add_le u (l • a)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl,hv _ ha,unit_norm h₁,mul_one] at h'
    exact (mul_le_mul_of_nonneg_left h' ht.le).trans_lt (by
      change cos r*(1+l) < ⟪u,a⟫+l
      linarith [mul_lt_mul_of_pos_right ht' hl,show cos r ≤ ⟪u,a⟫ from h₂])
  ext c
  rw [mem_face,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hc,hc'⟩
    exact or_iff_not_imp_left.mpr fun hc₁ => by_contra fun hc₂ =>
      h _ (mem_erase.mpr ⟨hc₂,hc⟩)
        ((lift_right (hv _ ha) (hv _ hc) (Ne.symm hc₁) hp).mp hc')
  rintro (rfl|rfl)
  · exact ⟨ha,lift_left (hv _ ha) hp⟩
  exact ⟨hb,(lift_right (hv _ ha) (hv _ hb) hn hp).mpr rfl⟩

def cost (V : Finset Space) (p : Dart) (r : ℝ) :=
  4*π*angular.real (loss V p.1 p.2 r)

theorem area (hv : Unit V) (ht : 0 < cos r) (ht' : cos r < 1) :
    capArea V r = 2*π*V.card*(1-cos r) - ∑ p ∈ edges V (cos r), cost V p r := by
  let F := fun p : Dart => angular.real (loss V p.1 p.2 r)
  let D := (V ×ˢ V).filter (fun p => p.1 ≠ p.2)
  have h : ∑ p ∈ edges V (cos r), F p = ∑ p ∈ D, F p := by
    refine sum_subset (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_edges.mp hp).1⟩) ?_
    rintro ⟨a,b⟩ hp hn
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact loss_off hv ht ht' (mem_product.mp hp).1 (mem_product.mp hp).2 he hn
  have he : ∑ p ∈ D, F p + angular.real (caps V r) = (V.card:ℝ)*((1-cos r)/2) := by
    unfold D
    rw [union_sum hv,sum_filter,sum_product,← sum_add_distrib]
    calc
      _ = ∑ _a ∈ V, (1-cos r)/2 := by
        refine sum_congr rfl fun a ha => ?_
        rw [← cap_measure (hv _ ha) ht.le ht'.le,← show
          ∑ b ∈ V, F (a,b) = angular.real (unit ∩ {u : Space | cos r ≤ ⟪u,a⟫}) from loss_sum hv ha r]
        rw [← sum_filter,show V.filter (fun b => (a,b).1 ≠ (a,b).2) = V.erase a by
          ext; simp [ne_comm,and_comm]]
        exact sum_erase_add _ (fun b => F (a,b)) ha
      _ = _ := by simp
  rw [capArea,show ∑ p ∈ edges V (cos r), cost V p r =
    4*π*∑ p ∈ edges V (cos r), F p from (mul_sum ..).symm,h]
  linarith only [congrArg (fun i => 4*π*i) he]

end Liu.Link.Bend
