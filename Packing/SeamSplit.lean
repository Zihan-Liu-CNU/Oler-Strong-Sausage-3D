module

public import Packing.SeamTriangle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace

/-! ## DoubleEdge — Each short edge has two supporting faces and a unique orientation by height -/
namespace Liu.Link.HullGraph.Frame
open Module Finset
variable {α : Type} {T F G R S : Finset α} {L : Submodule ℝ (α → ℝ)}
  [FiniteDimensional ℝ L] {N : α → Finset α} {i j k : α} {B : Type} [AddCommMonoid B]
variable (D : Frame T L N)
include D

theorem incident_card (hd : 4 ≤ finrank ℝ L) (ht : 3 ≤ T.card)
    (hi : i ∈ T) (hj : j ∈ N i) : (D.incident i j).card = 2 := by
  refine le_antisymm ?_ (D.two_faces hd ht hi hj)
  let A := cut L (ev i)
  let C := cut A (ev j)
  have ht' := D.inside i hi hj
  have hc : finrank ℝ C ≤ 2 := by
    have h : finrank ℝ C < finrank ℝ A := drop _ (D.height_mem hi)
      (D.height_ne hi ht' (D.ne i hi j hj).symm)
    have : finrank ℝ A < finrank ℝ L := D.rank_at hi
    have := D.rank
    omega
  choose! w hw using fun H (h : H ∈ D.faces) => (D.face_info h).2.1
  apply at_most_two (L := C) (y := 0) (w := w) (.inl hc)
  · intro H h
    obtain ⟨h,h₁,h₂⟩ := mem_filter.mp h
    exact ⟨⟨(hw H h).mem,(hw H h).zero i h₁⟩,(hw H h).zero j h₂⟩
  intro H h K h' hh
  have ha := (mem_filter.mp h).1
  have hb := (mem_filter.mp h').1
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ H, z ∉ K := by
    by_contra! he
    exact hh (D.maximal ha hb fun _ h => he _ h)
  have hz'' := (D.face_info ha).1 hz
  exact ⟨ev z,rfl,(hw H ha).zero z hz,(hw K hb).pos z hz'' hz',
    fun J hJ => (hw J (mem_filter.mp hJ).1).nn hz''⟩

def links (D : Frame T L N) (F : Finset α) :=
  (F ×ˢ F).filter fun e => e.2 ∈ N e.1 ∧ D.x e.1 < D.x e.2

theorem mem_links : (i,j) ∈ D.links F ↔ i ∈ F ∧ j ∈ F ∧ j ∈ N i ∧ D.x i < D.x j := by
  simp only [links,mem_filter,mem_product];tauto

theorem endpoints (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j)
    (hs : F ⊆ T) (f : α → α → B) :
    (∑ ij ∈ D.links F, (f ij.1 ij.2 + f ij.2 ij.1)) =
      ∑ i ∈ F, ∑ j ∈ (N i).filter (· ∈ F), f i j := by
  let g (i j : α) := if j ∈ N i ∧ D.x i < D.x j then f j i else 0
  rw [links,sum_filter,sum_product]
  conv_rhs =>
    arg 2; ext i
    rw [show (N i).filter (· ∈ F) = F.filter (· ∈ N i) by
      ext j; simp [and_comm],sum_filter]
  have he : (∑ i ∈ F, ∑ j ∈ F, g i j) = ∑ i ∈ F, ∑ j ∈ F, g j i := sum_comm
  let h (i j : α) := if j ∈ N i ∧ D.x i < D.x j then f i j else 0
  calc
    _ = (∑ i ∈ F, ∑ j ∈ F, h i j) + ∑ i ∈ F, ∑ j ∈ F, g i j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      unfold h g
      split <;> simp
    _ = _ := by
      rw [he,← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hm : i ∈ N j ↔ j ∈ N i := ⟨hr j (hs hj) i (hs hi),hr i (hs hi) j (hs hj)⟩
      by_cases hn : j ∈ N i
      · have hne := D.ne _ (hs hi) _ hn
        rcases lt_or_gt_of_ne (show D.x i ≠ D.x j from fun e => hne (D.inject (hs hi) (hs hj) e)) with hh|hh <;>
          simp [g,h,hm,hn,hh,hh.not_gt]
      simp [g,h,hm,hn]

theorem links_card (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j) (hs : F ⊆ T) :
    2*(D.links F).card = boundary N F := by
  simpa [boundary,mul_comm] using D.endpoints hr hs (fun _ _ => (1:ℕ))

theorem cancel (hd : 4 ≤ finrank ℝ L) (ht : 3 ≤ T.card)
    (tw : ∀ q : B, q+q = 0) (w : α × α → B) :
    ∑ F ∈ D.faces, ∑ e ∈ D.links F, w e = 0 := by
  have hr (F) (hF : F ∈ D.faces) :
      D.links F = (D.links T).filter (fun e => e.1 ∈ F ∧ e.2 ∈ F) := by
    ext ⟨i,j⟩
    simp only [D.mem_links,mem_filter]
    have hs := (D.face_info hF).1
    exact ⟨fun h => ⟨⟨hs h.1,hs h.2.1,h.2.2⟩,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1.2.2⟩⟩
  rw [sum_congr rfl (show ∀ F ∈ D.faces, (∑ e ∈ D.links F, w e) =
      ∑ e ∈ D.links T, if e.1 ∈ F ∧ e.2 ∈ F then w e else 0 from
      fun F hf => by rw [hr F hf,sum_filter]),sum_comm]
  refine sum_eq_zero fun ⟨i,j⟩ hij => ?_
  obtain ⟨hi,_,hj,_⟩ := D.mem_links.mp hij
  simp only [← sum_filter,sum_const]
  change (D.incident i j).card • w (i,j) = 0
  rw [D.incident_card hd ht hi hj,two_smul,tw]

end Liu.Link.HullGraph.Frame

/-! ## SpareEdge — Temporarily adding a missing edge of a triangular supporting face -/
namespace Liu.Link.HullGraph.Frame
open Module Finset
variable {α : Type} {T F G R S : Finset α} {L : Submodule ℝ (α → ℝ)}
  [FiniteDimensional ℝ L] {N : α → Finset α} {i j k : α} {B : Type} [AddCommMonoid B]
variable (D : Frame T L N)
include D

theorem complete_pair (hf : F ∈ D.faces) (hc : F.card = 3)
    (he : boundary N F < 6) (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j) :
    ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ j ∉ N i ∧
      ∃ w ∈ L, w i = 0 ∧ w j = 0 ∧ ∀ z ∈ T, z ≠ i → z ≠ j → 0 < w z := by
  obtain ⟨hs,⟨f,base⟩,a,ha,b,hab,hb,c,hc',hca,hcb⟩ := D.face_info hf
  have hab' := D.ne _ (hs ha) _ hab
  have heq : F = {a,b,c} := by
    refine (eq_of_subset_of_card_le (s := ({a,b,c} : Finset α)) ?_ ?_).symm
    · simp [insert_subset_iff,ha,hb,hc']
    rw [hc];simp [hab',hca.symm,hcb.symm]
  have chooseEnd : ∃ i ∈ F, ∃ z ∈ F, z ∈ N i ∧ c ≠ i ∧ c ≠ z ∧ c ∉ N i := by
    by_cases h : c ∈ N a
    · by_cases h' : c ∈ N b
      · have hm : (N a).filter (· ∈ F) ⊇ ({b,c} : Finset α) := by simp [insert_subset_iff,h,hab,hb,hc']
        have hn : (N b).filter (· ∈ F) ⊇ ({a,c} : Finset α) := by
          simp [insert_subset_iff,h',hr a (hs ha) b (hs hb) hab,ha,hc']
        have ho : (N c).filter (· ∈ F) ⊇ ({a,b} : Finset α) := by
          simp [insert_subset_iff,hr a (hs ha) c (hs hc') h,hr b (hs hb) c (hs hc') h',ha,hb]
        have ha' := card_le_card hm
        have hb' := card_le_card hn
        have hc'' := card_le_card ho
        rw [card_pair hcb.symm] at ha'
        rw [card_pair hca.symm] at hb'
        rw [card_pair hab'] at hc''
        unfold boundary at he
        have h₁ : a ∉ ({b,c} : Finset α) := by simp [hab',hca.symm]
        conv_lhs at he => arg 1; rw [heq]
        rw [sum_insert h₁,sum_pair hcb.symm] at he
        omega
      exact ⟨b,hb,a,ha,hr a (hs ha) b (hs hb) hab,hcb,hca,h'⟩
    exact ⟨a,ha,b,hb,hab,hca,hcb,h⟩
  obtain ⟨i,hi,z,hz,hiz,hci,hcz,hmiss⟩ := chooseEnd
  refine ⟨i,hi,c,hc',hci.symm,hmiss,?_⟩
  have hiz' := D.ne _ (hs hi) _ hiz
  have hh : F = {i,c,z} := by
    refine (eq_of_subset_of_card_le (s := ({i,c,z} : Finset α)) ?_ ?_).symm
    · simp [insert_subset_iff,hi,hz,hc']
    rw [hc];simp [hiz',hci.symm,hcz]
  obtain ⟨hw,hw₁,hw₂,hw₃⟩ := D.edge _ (hs hi) _ hiz
  let v := D.height i
  have hv : v ∈ L := (D.height_mem (hs hi)).1
  have hvi : v i = 0 := (D.height_mem (hs hi)).2
  have hvz : v z ≠ 0 := D.height_ne (hs hi) (hs hz) hiz'.symm
  have hp := hw₃ c (hs hc') hci hcz
  let g := v z • (v - (v c / D.w i z c) • D.w i z)
  have hg := L.smul_mem (v z) (L.sub_mem hv (L.smul_mem (v c / D.w i z c) hw))
  have hgi : g i = 0 := by simp [g,hvi,hw₁]
  have hgc : g c = 0 := by simp [g,div_mul_cancel₀ _ hp.ne']
  have hgz : 0 < g z := by simpa [g,hw₂,sq] using sq_pos_of_ne_zero hvz
  let G := T \ F
  let q (u) := -g u/f u
  let M := (∑ u ∈ G, |q u|)+1
  refine ⟨g + M • f,L.add_mem hg (L.smul_mem _ base.mem),by simp [hgi,base.zero i hi],
    by simp [hgc,base.zero c hc'],?_⟩
  intro t ht hti htc
  by_cases h : t ∈ F
  · have ht' : t = z := by rw [hh] at h;simpa [hti,htc] using h
    simpa [ht',base.zero z hz] using hgz
  have hp' := base.pos t ht h
  have hle := single_le_sum (f := fun u => |q u|) (fun u _ => abs_nonneg _) (mem_sdiff.mpr ⟨ht,h⟩)
  have hl : q t < M := by unfold M G at *; linarith [le_abs_self (q t)]
  have := (div_lt_iff₀ hp').mp hl
  change 0 < g t + M*f t
  linarith

def extra (N : α → Finset α) (i j a : α) :=
  if a = i then insert j (N a) else if a = j then insert i (N a) else N a

theorem extend_pair (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j)
    {w : α → ℝ} (hw : w ∈ L) (hw₁ : w i = 0) (hw₂ : w j = 0)
    (hw₃ : ∀ z ∈ T, z ≠ i → z ≠ j → 0 < w z) :
    ∃ D' : Frame T L (extra N i j), D'.x = D.x ∧ D.faces ⊆ D'.faces := by
  have ha (a b) : b ∈ extra N i j a ↔ b ∈ N a ∨ a = i ∧ b = j ∨ a = j ∧ b = i := by
    unfold extra
    split_ifs <;> grind
  let g := fun a b => if b ∈ N a then D.w a b else w
  have he (a) (h : a ∈ T) (b) (hb : b ∈ extra N i j a) :
      g a b ∈ L ∧ g a b a = 0 ∧ g a b b = 0 ∧
      ∀ z ∈ T, z ≠ a → z ≠ b → 0 < g a b z := by
    unfold g;split
    next h' => exact D.edge a h b h'
    next h' =>
      rcases ((ha a b).mp hb).resolve_left h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hw,hw₁,hw₂,hw₃⟩
      exact ⟨hw,hw₂,hw₁,fun z hz a b => hw₃ z hz b a⟩
  have hin (a) (h : a ∈ T) : extra N i j a ⊆ T := by
    intro b hb
    rcases (ha a b).mp hb with hb|⟨_,rfl⟩|⟨_,rfl⟩
    · exact D.inside a h hb
    · exact hj
    exact hi
  have hn (a) (h : a ∈ T) (b) (hb : b ∈ extra N i j a) : a ≠ b := by
    rcases (ha a b).mp hb with hb|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact D.ne a h b hb
    · exact hne
    exact hne.symm
  refine ⟨⟨D.rank,D.faithful,D.o,D.one,D.one_val,D.x,D.linear,D.inject,hin,hn,g,he⟩,rfl,?_⟩
  intro F hF
  obtain ⟨hs,hf,a,ha',b,hb,hb',h⟩ := D.face_info hF
  exact mem_filter.mpr ⟨mem_powerset.mpr hs,hf,a,ha',b,(ha _ _).mpr (.inl hb),hb',h⟩

end Liu.Link.HullGraph.Frame

/-! ## BoundaryBudget — Counting incomplete faces and identifying equality when there are more than five edges -/
namespace Liu.Link.HullGraph.Frame
open Module Finset
variable {α : Type} {T F G R S : Finset α} {L : Submodule ℝ (α → ℝ)}
  [FiniteDimensional ℝ L] {N : α → Finset α} {i j k : α} {B : Type} [AddCommMonoid B]
variable (D : Frame T L N)
include D

def holes (D : Frame T L N) := D.faces \ D.full
def width (D : Frame T L N) (I : Finset (Finset α)) :=
  ∑ F ∈ I, (D.links F).card

theorem holes_sub : D.holes ⊆ D.faces := sdiff_subset

theorem uniform (hF : F ∈ D.faces) :
    3 ≤ F.card ∧ (D.middle F).card+2 = F.card := by
  obtain ⟨hs,_,a,ha,b,hab,hb,z,hz,hza,hzb⟩ := D.face_info hF
  have ht : 2 < F.card := two_lt_card.mpr
    ⟨z,hz,a,ha,b,hb,hza,hzb,D.ne a (hs ha) b hab⟩
  exact ⟨ht,D.mid_card hs ht.le⟩

theorem surplus (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j) (hF : F ∈ D.faces) :
    2*(D.links F).card + D.slack F = 6*(D.middle F).card := by
  rw [D.links_card hr (D.face_info hF).1,slack]
  exact Nat.add_sub_of_le ((D.boundary_le hF).trans (D.mid_large hF))

theorem dichotomy (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j) (hF : F ∈ D.holes) :
    (D.links F).card + 3 ≤ D.slack F ∨
      ((D.links F).card = D.slack F ∧
        (F.card = 3 ∧ (D.links F).card = 2 ∨ F.card = 4 ∧ (D.links F).card = 4)) := by
  obtain ⟨hf,hn⟩ := mem_sdiff.mp hF
  have hu := D.uniform hf
  have hs := D.surplus hr hf
  have hb := D.boundary_le hf
  have he := D.links_card hr (D.face_info hf).1
  have hx : ¬ (F.card = 3 ∧ boundary N F = 6) := fun h => hn (mem_filter.mpr ⟨hf,h⟩)
  omega

theorem tight_rank (ht : 5 ≤ T.card) (he : 6*T.card < (∑ i ∈ T, (N i).card) + 18) :
    4 ≤ finrank ℝ L := by
  by_contra! h
  have hu : ∑ i ∈ T, (N i).card ≤ ∑ _ ∈ T, 2 :=
    sum_le_sum fun i hi => D.degree hi (Finset.Subset.refl _) (.inl (by omega))
  simp only [sum_const,smul_eq_mul] at hu
  omega

theorem budget (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j)
    (ht : 5 ≤ T.card) (he : 6*T.card < (∑ i ∈ T, (N i).card) + 18)
    (hb : 5 < D.width D.holes) :
    D.width D.holes = 8 ∧
    (∑ F ∈ D.faces, (D.middle F).card) = 2*(D.middle T).card ∧
    ∀ F ∈ D.holes, F.card = 3 ∧ (D.links F).card = 2 ∨ F.card = 4 ∧ (D.links F).card = 4 := by
  have hd := D.tight_rank ht he
  have h₁ : 2*(∑ i ∈ T, (N i).card) ≤ ∑ F ∈ D.faces, boundary N F := by
    rw [← D.incident_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sum_congr rfl (show ∀ j ∈ N i, (D.incident i j).card = 2 from
      fun _ hj => D.incident_card hd (by omega) hi hj)]
    simp [mul_comm]
  have h₂ : (∑ F ∈ D.faces, boundary N F) + (∑ F ∈ D.faces, D.slack F) =
      6*∑ F ∈ D.faces, (D.middle F).card := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun F hf => Nat.add_sub_of_le ((D.boundary_le hf).trans (D.mid_large hf))
  have h₃ : (∑ F ∈ D.holes, D.slack F) ≤ ∑ F ∈ D.faces, D.slack F :=
    sum_le_sum_of_subset_of_nonneg D.holes_sub (fun _ _ _ => Nat.zero_le _)
  have h₄ (F) (hf : F ∈ D.holes) : (D.links F).card ≤ D.slack F := by
    have := D.dichotomy hr hf;omega
  have h₅ : D.width D.holes ≤ ∑ F ∈ D.holes, D.slack F := sum_le_sum h₄
  have h₆ := D.mid_sum
  have h₇ := D.mid_card (Finset.Subset.refl _) (by omega : 2 ≤ T.card)
  obtain ⟨a,ha⟩ := parity T N D.x D.inside hr
    (fun i hi j hj h => D.ne _ hi _ hj (D.inject hi (D.inside _ hi hj) h))
  have h₈ : ∀ F ∈ D.holes, (F.card = 3 ∧ (D.links F).card = 2 ∨
      F.card = 4 ∧ (D.links F).card = 4) := by
    intro F hf
    rcases D.dichotomy hr hf with hh|hh
    · have hu := sum_le_sum (s := D.holes.erase F) fun G hg => h₄ G (mem_of_mem_erase hg)
      have hh' := sum_erase_add D.holes (fun F => (D.links F).card) hf
      have hl := sum_erase_add D.holes D.slack hf
      unfold width at *
      omega
    exact hh.2
  have hf : D.width D.holes = 2*∑ F ∈ D.holes, (D.middle F).card := by
    rw [width,mul_sum]
    exact sum_congr rfl fun F hh => by have := D.uniform (D.holes_sub hh);have := h₈ _ hh; omega
  have hg : ∑ F ∈ D.full, (D.middle F).card = D.full.card := by
    rw [sum_congr rfl (show ∀ F ∈ D.full, (D.middle F).card = 1 from by
      intro F hf
      obtain ⟨hf,hc,_⟩ := mem_filter.mp hf
      have := D.uniform hf;omega)]
    simp
  have hfull : D.full ⊆ D.faces := filter_subset ..
  have hg' := sum_sdiff (f := fun F => (D.middle F).card) hfull
  change (∑ F ∈ D.holes, (D.middle F).card) + _ = _ at hg'
  have h₉ : D.width D.faces = ∑ i ∈ T, (N i).card := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [width,mul_sum,mul_sum]
    have hu : (∑ i ∈ T, ∑ j ∈ N i, (D.incident i j).card) = ∑ i ∈ T, 2*(N i).card := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_congr rfl (show ∀ j ∈ N i, (D.incident i j).card = 2 from
        fun _ hj => D.incident_card hd (by omega) hi hj)]
      simp [mul_comm]
    rw [← hu,D.incident_sum]
    exact sum_congr rfl fun _ hF => D.links_card hr (D.face_info hF).1
  have hg'' : D.width D.holes + 3*D.full.card = D.width D.faces := by
    have he' : D.width D.full = 3*D.full.card := by
      rw [width,sum_congr rfl (show ∀ F ∈ D.full, (D.links F).card = 3 from by
        intro F hf
        obtain ⟨hf,_,hb⟩ := mem_filter.mp hf
        have := D.links_card hr (D.face_info hf).1
        omega)]
      simp [mul_comm]
    rw [← he']
    exact sum_sdiff (f := fun F => (D.links F).card) hfull
  exact ⟨by omega,by omega,h₈⟩

end Liu.Link.HullGraph.Frame

/-! ## PairBoundary — A missing edge belongs to another triangle in the equality case -/
namespace Liu.Link.HullGraph.Frame
open Module Finset
variable {α : Type} {T F G R S : Finset α} {L : Submodule ℝ (α → ℝ)}
  [FiniteDimensional ℝ L] {N : α → Finset α} {i j k : α} {B : Type} [AddCommMonoid B]
variable (D : Frame T L N)
include D

theorem no_extra {N' : α → Finset α} (D' : Frame T L N') (he : D'.x = D.x)
    (hs : D.faces ⊆ D'.faces)
    (ht : (∑ F ∈ D.faces, (D.middle F).card) = 2*(D.middle T).card) :
    D'.faces = D.faces := by
  have hm : D'.middle = D.middle := by funext F;rw [middle,middle,he]
  by_contra hn

  have h : (∑ F ∈ D.faces, (D'.middle F).card) < ∑ F ∈ D'.faces, (D'.middle F).card := by
    obtain ⟨F,hF,hF'⟩ : ∃ F ∈ D'.faces, F ∉ D.faces := by
      by_contra! hh; exact hn (Subset.antisymm (fun F hf => hh F hf) hs)
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun G => (D'.middle G).card)
      (show insert F D.faces ⊆ D'.faces from insert_subset_iff.mpr ⟨hF,hs⟩)
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hF'] at hh
    have := D'.uniform hF
    omega
  have hh := D'.mid_sum
  rw [hm] at h hh
  omega

omit D in
theorem extra_mem (a b : α) (hne : i ≠ j) :
    b ∈ extra N i j a ↔ b ∈ N a ∨ a = i ∧ b = j ∨ a = j ∧ b = i := by
  unfold extra; split_ifs <;> grind

omit D in
theorem change_ends (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j)
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) (hn : j ∉ N i)
    (h₁ : i ∈ F) (h₂ : j ∈ F) (f : α → B) :
    (∑ a ∈ F, ∑ _ ∈ (extra N i j a).filter (· ∈ F), f a) =
    (∑ a ∈ F, ∑ _ ∈ (N a).filter (· ∈ F), f a) + (f i + f j) := by
  have hn' : i ∉ N j := fun h => hn (hr j hj i hi h)
  have he (a) : (∑ _ ∈ (extra N i j a).filter (· ∈ F), f a) =
      (∑ _ ∈ (N a).filter (· ∈ F), f a) +
      ((if i = a then f i else 0) + (if j = a then f j else 0)) := by
    by_cases hh : a = i
    · subst a
      rw [extra,ite_eq_left rfl,filter_insert,ite_eq_left h₂,sum_insert (by simp [hn])]
      simp [hne.symm,add_comm]
    by_cases hh' : a = j
    · subst a
      rw [extra,ite_eq_right hne.symm,ite_eq_left rfl,filter_insert,ite_eq_left h₁,sum_insert (by simp [hn'])]
      simp [hne,add_comm]
    simp [extra,hh,hh',Ne.symm hh,Ne.symm hh']
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left h₁,ite_eq_left h₂]

theorem all_two (hF : F ∈ D.faces) (hf : boundary N F = 2*F.card)
    (i) (hi : i ∈ F) : ((N i).filter (· ∈ F)).card = 2 := by
  obtain ⟨hs,⟨f,hf'⟩,_⟩ := D.face_info hF
  have hu (j) (hj : j ∈ F) : ((N j).filter (· ∈ F)).card ≤ 2 :=
    D.degree (hs hj) (filter_subset ..) (.inr
      ⟨f,⟨hf'.mem,hf'.zero _ hj⟩,hf'.ne,fun _ h => hf'.zero _ (mem_filter.mp h).2⟩)
  by_contra hn
  have h := sum_lt_sum hu ⟨i,hi,lt_of_le_of_ne (hu i hi) hn⟩
  rw [sum_const,smul_eq_mul,mul_comm] at h
  exact (lt_irrefl _) (hf ▸ (show boundary N F < 2*F.card from h))

def evenEnds (D : Frame T L N) (I : Finset (Finset α)) : Prop :=
  ∀ {B : Type} [AddCommMonoid B], (∀ z : B, z+z = 0) → ∀ f : α → B,
    (∑ F ∈ I, ∑ e ∈ D.links F, (f e.1 + f e.2)) = 0

theorem saturated (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j)
    (hF : F ∈ D.faces) (hf : boundary N F = 2*F.card) :
    D.evenEnds {F} := by
  intro B _ tw f
  rw [sum_singleton,D.endpoints hr (D.face_info hF).1 (fun i _ => f i)]
  refine sum_eq_zero fun i hi => ?_
  rw [sum_const,D.all_two hF hf i hi,two_smul,tw]

theorem partner (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j)
    (ht : 5 ≤ T.card) (he : 6*T.card < (∑ i ∈ T, (N i).card) + 18)
    (hb : 5 < D.width D.holes) (hh : ∀ F ∈ D.holes, F.card = 3 ∧ (D.links F).card = 2)
    (hF : F ∈ D.holes) : ∃ G ∈ D.holes, F ≠ G ∧ D.evenEnds {F,G} := by
  have hf := D.holes_sub hF
  have hf' := (D.face_info hf).1
  obtain ⟨hc,hn⟩ := hh F hF
  have hm := D.links_card hr hf'
  obtain ⟨i,hi,j,hj,hne,hni,w,hw,h₁,h₂,h₃⟩ := D.complete_pair hf hc (by omega) hr
  obtain ⟨D',he',hs⟩ := D.extend_pair (hf' hi) (hf' hj) hne hw h₁ h₂ h₃
  have hd := D.no_extra D' he' hs (D.budget hr ht he hb).2.1
  have hji : j ∈ extra N i j i := (extra_mem _ _ hne).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have ha : F ∈ D'.incident i j := mem_filter.mpr ⟨hs hf,hi,hj⟩
  have ha' := D'.incident_card (D.tight_rank ht he) (by omega) (hf' hi) hji
  obtain ⟨G,hG⟩ := card_pos.mp (show 0 < (D'.incident i j \ {F}).card by
    rw [sdiff_singleton_eq_erase,card_erase_of_mem ha,ha'];decide)
  obtain ⟨hG,hne'⟩ := mem_sdiff.mp hG
  have hfg : F ≠ G := by simpa [ne_comm] using hne'
  obtain ⟨hg,hgi,hgj⟩ := mem_filter.mp hG
  have hg' : G ∈ D.faces := hd ▸ hg
  have changed {H} (h₁ : i ∈ H) (h₂ : j ∈ H) :
      boundary (extra N i j) H = boundary N H + 2 := by
    simpa [boundary] using change_ends hr (hf' hi) (hf' hj) hne hni h₁ h₂ (fun _ => (1:ℕ))
  have hg'' : G ∈ D.holes := by
    refine mem_sdiff.mpr ⟨hg',fun h => ?_⟩
    have := changed hgi hgj
    have := D'.boundary_le hg
    obtain ⟨_,hh₁,hh₂⟩ := mem_filter.mp h
    omega
  refine ⟨G,hg'',hfg,?_⟩
  intro B _ tw f
  have aux (H) (hH : H ∈ D.holes) (hi' : i ∈ H) (hj' : j ∈ H) :
      ∑ e ∈ D.links H, (f e.1 + f e.2) = f i + f j := by
    have hh' := hh H hH
    have hu := D.links_card hr (D.face_info (D.holes_sub hH)).1
    have hm' := changed hi' hj'
    have hs' := D'.all_two (hs (D.holes_sub hH)) (by omega)
    have hz := change_ends hr (hf' hi) (hf' hj) hne hni hi' hj' f
    have h₀ : (∑ a ∈ H, ∑ _ ∈ (extra N i j a).filter (· ∈ H), f a) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      rw [sum_const,hs' a ha,two_smul,tw]
    rw [D.endpoints hr (D.face_info (D.holes_sub hH)).1 (fun i _ => f i)]
    rw [hz] at h₀
    exact calc
      _ = (∑ a ∈ H, ∑ _ ∈ (N a).filter (· ∈ H), f a) + ((f i+f j)+(f i+f j)) := by rw [tw,add_zero]
      _ = f i+f j := by rw [← add_assoc,h₀,zero_add]
  rw [sum_pair hfg,aux F hF hi hj,aux G hg'' hgi hgj,tw]

end Liu.Link.HullGraph.Frame

/-! ## SeamSplit — Partitioning the remaining edges into two groups of four in the eight-edge case -/
namespace Liu.Link.HullGraph.Frame
open Module Finset
variable {α : Type} {T F G R S : Finset α} {L : Submodule ℝ (α → ℝ)}
  [FiniteDimensional ℝ L] {N : α → Finset α} {i j k : α} {B : Type} [AddCommMonoid B]
variable (D : Frame T L N)
include D

theorem split_holes (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j)
    (ht : 5 ≤ T.card) (he : 6*T.card < (∑ i ∈ T, (N i).card) + 18) :
    ∃ I ⊆ D.holes, D.evenEnds I ∧
      (D.width I = 0 ∧ D.width (D.holes \ I) ≤ 5 ∨
       D.width I = 4 ∧ D.width (D.holes \ I) = 4) := by
  by_cases hb : 5 < D.width D.holes
  · obtain ⟨hs,_,hh⟩ := D.budget hr ht he hb
    suffices ∃ I ⊆ D.holes, D.evenEnds I ∧ D.width I = 4 by
      obtain ⟨I,hI,hv,hg⟩ := this
      refine ⟨I,hI,hv,.inr ⟨hg,?_⟩⟩
      have h : D.width (D.holes \ I) + D.width I = D.width D.holes :=
        sum_sdiff (f := fun F => (D.links F).card) hI
      omega
    by_cases h : ∃ F ∈ D.holes, F.card = 4
    · obtain ⟨F,hF,hc⟩ := h
      have hf := D.holes_sub hF
      have := D.links_card hr (D.face_info hf).1
      have := hh F hF
      refine ⟨{F},singleton_subset_iff.mpr hF,D.saturated hr hf (by omega),?_⟩
      rw [width,sum_singleton];omega
    push Not at h
    have hh' (F) (hf : F ∈ D.holes) := (hh F hf).resolve_right (fun t => h F hf t.1)
    obtain ⟨F,hF⟩ := Finset.ne_empty_iff_nonempty.mp
      (show D.holes ≠ ∅ from fun he => by simp [he,width] at hs)
    obtain ⟨G,hG,hne,hv⟩ := D.partner hr ht he hb hh' hF
    refine ⟨{F,G},insert_subset_iff.mpr ⟨hF,singleton_subset_iff.mpr hG⟩,hv,?_⟩
    rw [width,sum_pair hne,(hh' _ hF).2,(hh' _ hG).2]
  exact ⟨∅,empty_subset _,by intro B _ tw f;simp,.inl (by simp [width] at hb ⊢; omega)⟩

def trace (D : Frame T L N) (I : Finset (Finset α)) (w : α × α → B) :=
  ∑ F ∈ I, ∑ e ∈ D.links F, w e

theorem trace_eq {A : Type} [AddCommGroup A] (hd : 4 ≤ finrank ℝ L) (ht : 3 ≤ T.card)
    (tw : ∀ q : A, q+q = 0) (w : α × α → A) :
    D.trace D.full w = D.trace D.holes w := by
  have h : D.trace D.holes w + D.trace D.full w = 0 :=
    (sum_sdiff (f := fun F => ∑ e ∈ D.links F, w e)
      (show D.full ⊆ D.faces from filter_subset ..)).trans (D.cancel hd ht tw w)
  exact add_left_cancel (h.trans (tw (D.trace D.holes w)).symm)

theorem tri_trace (hf : F ∈ D.full) (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k)
    (he : F = {i,j,k}) (w : α → α → B) (hw : ∀ a b, w a b = w b a) :
    (∑ e ∈ D.links F, w e.1 e.2) = w i j + w j k + w k i := by
  obtain ⟨hf,hc,hb⟩ := mem_filter.mp hf
  have hs := (D.face_info hf).1
  have hn (a) (ha : a ∈ F) : a ∉ N a := fun h => D.ne _ (hs ha) _ h rfl
  let f := fun a b => if b ∈ N a ∧ D.x a < D.x b then w a b else 0
  have hx (a) (ha : a ∈ F) (b) (hb' : b ∈ F) (hne : a ≠ b) : f a b + f b a = w a b := by
    have ha' := Triangle.full_adjacent hn hc hb ha hb' hne
    have hb'' := Triangle.full_adjacent hn hc hb hb' ha hne.symm
    rcases lt_or_gt_of_ne (fun h => hne (D.inject (hs ha) (hs hb') h)) with h|h
    · simp [f,ha',h,not_lt_of_ge h.le]
    · simp [f,hb'',h,not_lt_of_ge h.le,hw b a]
  rw [links,sum_filter,sum_product]
  change (∑ a ∈ F, ∑ b ∈ F, f a b) = _
  have hz (a) : f a a = 0 := by simp [f]
  subst F
  rw [← hx i (by simp) j (by simp) hi,← hx j (by simp) k (by simp) hk,
    ← hx k (by simp) i (by simp) hj.symm]
  simp only [sum_insert (show i ∉ ({j,k} : Finset α) by simp [hi,hj]),sum_pair hk,hz]
  abel

end Liu.Link.HullGraph.Frame
