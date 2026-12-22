module

public import Packing.CountEdges

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical RealInnerProductSpace

/-! ## SupportRank — Convex hull graphs and the two boundary rays of a planar cone -/
namespace Liu.Link.HullGraph
open Module Finset
variable {α β : Type} {L : Submodule ℝ (α → ℝ)} [FiniteDimensional ℝ L]
variable {f g y : α → ℝ} {T : Finset α} {i j : α}

abbrev Form (α : Type) := (α → ℝ) →ₗ[ℝ] ℝ
abbrev ev (i : α) : Form α := LinearMap.proj i
abbrev cut (L : Submodule ℝ (α → ℝ)) (φ : Form α) := L ⊓ LinearMap.ker φ

theorem drop (φ : Form α) (hf : f ∈ L) (h : φ f ≠ 0) :
    finrank ℝ (cut L φ) < finrank ℝ L := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_of_ne inf_le_left fun he => h (show f ∈ cut L φ from he.symm ▸ hf).2

theorem lower (L : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ L] (φ : Form α) :
    finrank ℝ L ≤ finrank ℝ (cut L φ) + 1 := by
  let F := φ.domRestrict L
  have hr : finrank ℝ (LinearMap.range F) ≤ 1 := by
    simpa using (LinearMap.range F).finrank_le
  have he : LinearMap.ker F ≤ Submodule.comap L.subtype (cut L φ) :=
    fun v hv => ⟨v.property,hv⟩
  have hi : finrank ℝ (LinearMap.ker F) ≤ finrank ℝ (cut L φ) := by
    let a : (LinearMap.ker F) →ₗ[ℝ] (cut L φ) :=
      (L.subtype.comp (LinearMap.ker F).subtype).codRestrict _ (fun v => he v.property)
    apply LinearMap.finrank_le_finrank_of_injective (f := a)
    intro v w hv
    exact Subtype.ext (Subtype.ext (congrArg (fun x : cut L φ => x.val) hv))
  have := F.finrank_range_add_finrank_ker
  omega

theorem proportional (hd : finrank ℝ L ≤ 1) (hf : f ∈ L) (hg : g ∈ L) (hp : f ≠ 0) :
    ∃ c : ℝ, c • f = g := by
  have hl : Submodule.span ℝ {f} ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf)
  have he := Submodule.eq_of_le_of_finrank_eq hl
    (le_antisymm (Submodule.finrank_mono hl) (by rw [finrank_span_singleton hp]; exact hd))
  exact Submodule.mem_span_singleton.mp (show g ∈ Submodule.span ℝ {f} from he.symm ▸ hg)

def Separate (I : Finset β) (w : β → α → ℝ) (y : α → ℝ) :=
  ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∃ φ : Form α,
    φ y = 0 ∧ φ (w a) = 0 ∧ 0 < φ (w b) ∧ ∀ c ∈ I, 0 ≤ φ (w c)

theorem at_most_two {I : Finset β} {w : β → α → ℝ}
    (hd : finrank ℝ L ≤ 2 ∨ finrank ℝ L ≤ 3 ∧ y ∈ L ∧ y ≠ 0)
    (hw : ∀ a ∈ I, w a ∈ L) (hs : Separate I w y) : I.card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp h
  obtain ⟨u,uy,ua,ub,un⟩ := hs a ha b hb hab
  obtain ⟨v,vy,vb,va,vn⟩ := hs b hb a ha hab.symm
  let A := cut L u
  let B := cut A v
  have d₁ : finrank ℝ A < finrank ℝ L := drop u (hw b hb) ub.ne'
  have d₂ : finrank ℝ B < finrank ℝ A := drop v (show w a ∈ A from ⟨hw a ha,ua⟩) va.ne'
  let p := v (w c)/v (w a)
  let q := u (w c)/u (w b)
  have hp : 0 ≤ p := div_nonneg (vn c hc) va.le
  have hq : 0 ≤ q := div_nonneg (un c hc) ub.le
  let e := w c - p • w a - q • w b
  have he : e ∈ B := by
    refine ⟨⟨L.sub_mem (L.sub_mem (hw c hc) (L.smul_mem p (hw a ha))) (L.smul_mem q (hw b hb)),?_⟩,?_⟩
    · change u e = 0
      simp [e,ua,q,div_mul_cancel₀ _ ub.ne']
    change v e = 0
    simp [e,vb,p,div_mul_cancel₀ _ va.ne']
  have hz (t : Form α) (ht : t y = 0) :
      t (w c) = p*t (w a) + q*t (w b) := by
    have h₀ : t e = 0 := by
      rcases hd with hd|⟨hd,hy,hy'⟩
      · have hB : B = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        rw [hB,Submodule.mem_bot] at he
        simp [he]
      obtain ⟨k,hk⟩ := proportional (L := B) (by omega) ⟨⟨hy,uy⟩,vy⟩ he hy'
      simp [← hk,ht]
    simp only [e,map_sub,map_smul,smul_eq_mul] at h₀
    linarith
  obtain ⟨t,ty,tc,ta,tn⟩ := hs c hc a ha hac.symm
  obtain ⟨t',ty',tc',tb',tn'⟩ := hs c hc b hb hbc.symm
  have h₀ : p = 0 := by
    by_contra! hh
    linarith only [tc,hz t ty,mul_pos (lt_of_le_of_ne hp (Ne.symm hh)) ta,mul_nonneg hq (tn b hb)]
  have h₁ : q = 0 := by
    by_contra! hh
    linarith only [tc',hz t' ty',mul_pos (lt_of_le_of_ne hq (Ne.symm hh)) tb',mul_nonneg hp (tn' a ha)]
  obtain ⟨t'',ty'',_,tc'',_⟩ := hs a ha c hc hac
  simp [hz t'' ty'',h₀,h₁] at tc''

end Liu.Link.HullGraph

/-! ## SupportFace — Supporting faces defined by nonnegative affine functions without a general-position assumption -/
namespace Liu.Link.HullGraph
open Module Finset
variable {α β : Type} {L : Submodule ℝ (α → ℝ)} [FiniteDimensional ℝ L]
variable {f g y : α → ℝ} {T : Finset α} {i j : α}

structure Frame (T : Finset α) (L : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ L]
    (N : α → Finset α) where
  rank : finrank ℝ L ≤ 4
  faithful : ∀ f ∈ L, (∀ i ∈ T, f i = 0) → f = 0
  o : α → ℝ
  one : o ∈ L
  one_val : ∀ i ∈ T, o i = 1
  x : α → ℝ
  linear : x ∈ L
  inject : Set.InjOn x T
  inside : ∀ i ∈ T, N i ⊆ T
  ne : ∀ i ∈ T, ∀ j ∈ N i, i ≠ j
  w : α → α → α → ℝ
  edge : ∀ i ∈ T, ∀ j ∈ N i, w i j ∈ L ∧ w i j i = 0 ∧ w i j j = 0 ∧
    ∀ z ∈ T, z ≠ i → z ≠ j → 0 < w i j z

structure Support (T : Finset α) (L : Submodule ℝ (α → ℝ)) (F : Finset α) (f : α → ℝ) : Prop where
  mem : f ∈ L
  ne : f ≠ 0
  sub : F ⊆ T
  zero : ∀ i ∈ F, f i = 0
  pos : ∀ i ∈ T, i ∉ F → 0 < f i

omit [FiniteDimensional ℝ L] in
theorem Support.nn {F : Finset α} (h : Support T L F f) (hi : i ∈ T) : 0 ≤ f i := by
  by_cases he : i ∈ F
  · exact (h.zero i he).ge
  exact (h.pos i hi he).le

variable {N : α → Finset α} {F G : Finset α}
namespace Frame
variable (D : Frame T L N)
include D

def faces (_D : Frame T L N) : Finset (Finset α) :=
  T.powerset.filter fun F => (∃ f, Support T L F f) ∧
    ∃ i ∈ F, ∃ j ∈ N i, j ∈ F ∧ ∃ z ∈ F, z ≠ i ∧ z ≠ j

theorem face_info (h : F ∈ D.faces) :
    F ⊆ T ∧ (∃ f, Support T L F f) ∧
    ∃ i ∈ F, ∃ j ∈ N i, j ∈ F ∧ ∃ z ∈ F, z ≠ i ∧ z ≠ j := by
  obtain ⟨hh,he⟩ := mem_filter.mp h
  exact ⟨mem_powerset.mp hh,he⟩

theorem rank_at (hi : i ∈ T) : finrank ℝ (cut L (ev i)) < finrank ℝ L :=
  drop _ D.one (show D.o i ≠ 0 by rw [D.one_val i hi]; norm_num)

def height (D : Frame T L N) (i : α) := D.x - D.x i • D.o

theorem height_at (hi : i ∈ T) (j : α) : D.height j i = D.x i - D.x j := by
  simp [height,D.one_val i hi]

theorem height_mem (hi : i ∈ T) : D.height i ∈ cut L (ev i) :=
  ⟨L.sub_mem D.linear (L.smul_mem _ D.one),show D.height i i = 0 by rw [D.height_at hi,sub_self]⟩

theorem height_ne (hi : i ∈ T) (hj : j ∈ T) (h : j ≠ i) : D.height i j ≠ 0 := by
  rw [D.height_at hj]
  exact sub_ne_zero.mpr fun he => h (D.inject hj hi he)

theorem maximal (ha : F ∈ D.faces) (hb : G ∈ D.faces) (hs : F ⊆ G) : F = G := by
  obtain ⟨hF,⟨f,hf⟩,i,hi,j,hij,hj,z,hz,hzi,hzj⟩ := D.face_info ha
  obtain ⟨hG,⟨g,hg⟩,_⟩ := D.face_info hb
  have hi' := hF hi
  let A := cut L (ev i)
  let B := cut A (ev j)
  let C := cut B (ev z)
  have h₁ : finrank ℝ A < finrank ℝ L := D.rank_at hi'
  have h₂ : finrank ℝ B < finrank ℝ A := drop _ (D.height_mem hi')
    (D.height_ne hi' (hF hj) (D.ne i hi' j hij).symm)
  obtain ⟨hw,hw₁,hw₂,hw₃⟩ := D.edge i hi' j hij
  have h₃ : finrank ℝ C < finrank ℝ B := drop _ (show D.w i j ∈ B from ⟨⟨hw,hw₁⟩,hw₂⟩)
    (hw₃ z (hF hz) hzi hzj).ne'
  have hf' : f ∈ C := ⟨⟨⟨hf.mem,hf.zero _ hi⟩,hf.zero _ hj⟩,hf.zero _ hz⟩
  have hg' : g ∈ C := ⟨⟨⟨hg.mem,hg.zero _ (hs hi)⟩,hg.zero _ (hs hj)⟩,hg.zero _ (hs hz)⟩
  obtain ⟨c,hc⟩ := proportional (by have := D.rank; omega) hg' hf' hg.ne
  apply Subset.antisymm hs
  intro t ht
  by_contra hh
  have ht' := (hf.pos t (hG ht) hh).ne'
  exact ht' (by rw [← hc,Pi.smul_apply,hg.zero t ht,smul_zero])

theorem degree (hi : i ∈ T) {I : Finset α} (hI : I ⊆ N i)
    (hr : finrank ℝ L ≤ 3 ∨ ∃ y ∈ cut L (ev i), y ≠ 0 ∧ ∀ j ∈ I, y j = 0) :
    I.card ≤ 2 := by
  have hl := D.rank_at hi
  have hm : ∃ y : α → ℝ, (finrank ℝ (cut L (ev i)) ≤ 2 ∨
      finrank ℝ (cut L (ev i)) ≤ 3 ∧ y ∈ cut L (ev i) ∧ y ≠ 0) ∧ ∀ j ∈ I, y j = 0 := by
    rcases hr with h|⟨y,hy,hy',hh⟩
    · exact ⟨0,.inl (by omega),fun _ _ => rfl⟩
    exact ⟨y,.inr ⟨by have := D.rank; omega,hy,hy'⟩,hh⟩
  obtain ⟨y,hy,hy'⟩ := hm
  apply at_most_two (w := D.w i) hy
  · intro a ha
    exact ⟨(D.edge _ hi _ (hI ha)).1,(D.edge _ hi _ (hI ha)).2.1⟩
  intro a ha b hb hab
  have hat := D.inside _ hi (hI ha)
  have hne := (D.ne _ hi a (hI ha)).symm
  refine ⟨ev a,hy' a ha,(D.edge _ hi _ (hI ha)).2.2.1,
    (D.edge _ hi _ (hI hb)).2.2.2 _ hat hne hab,?_⟩
  intro c hc
  by_cases he : a = c
  · subst c; exact (D.edge _ hi _ (hI ha)).2.2.1.ge
  exact ((D.edge _ hi _ (hI hc)).2.2.2 _ hat hne he).le

end Frame

end Liu.Link.HullGraph

/-! ## EdgeFaces — Rotating a supporting plane to find the faces on either side of an edge -/
namespace Liu.Link.HullGraph
open Module Finset
variable {α β : Type} {L : Submodule ℝ (α → ℝ)} [FiniteDimensional ℝ L]
variable {f g y : α → ℝ} {T : Finset α} {i j : α}

variable {N : α → Finset α} {F G : Finset α}
namespace Frame
variable (D : Frame T L N)
include D

theorem support_face (hi : i ∈ T) (hj : j ∈ N i)
    (hf : f ∈ L) (hn : ∀ t ∈ T, 0 ≤ f t)
    (h₁ : f i = 0) (h₂ : f j = 0) {z u : α} (hz : z ∈ T) (hzi : z ≠ i) (hzj : z ≠ j)
    (h₃ : f z = 0) (_hu : u ∈ T) (h₄ : 0 < f u) :
    ∃ F ∈ D.faces, i ∈ F ∧ j ∈ F ∧ z ∈ F ∧ u ∉ F := by
  let F := T.filter fun a => f a = 0
  have ha : i ∈ F := mem_filter.mpr ⟨hi,h₁⟩
  have hb : j ∈ F := mem_filter.mpr ⟨D.inside _ hi hj,h₂⟩
  have hc : z ∈ F := mem_filter.mpr ⟨hz,h₃⟩
  refine ⟨F,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),⟨f,hf,
    fun hh => h₄.ne' (by rw [hh]; rfl),filter_subset ..,fun _ ht => (mem_filter.mp ht).2,?_⟩,
    i,ha,j,hj,hb,z,hc,hzi,hzj⟩,ha,hb,hc,fun hh => h₄.ne' (mem_filter.mp hh).2⟩
  exact fun t ht ht' => lt_of_le_of_ne (hn _ ht) fun he => ht' (mem_filter.mpr ⟨ht,he.symm⟩)

def incident (D : Frame T L N) (i j : α) :=
  D.faces.filter fun F => i ∈ F ∧ j ∈ F

theorem two_faces (hr : 4 ≤ finrank ℝ L) (ht : 3 ≤ T.card) (hi : i ∈ T) (hj : j ∈ N i) :
    2 ≤ (D.incident i j).card := by
  let A := cut L (ev i)
  let B := cut A (ev j)
  let U := T.filter fun z => z ≠ i ∧ z ≠ j
  have hu : U.Nonempty := by
    by_contra h
    have hc : T ⊆ {i,j} := by
      intro t ht
      simp only [mem_insert,mem_singleton]
      by_contra! hn
      exact h ⟨t,mem_filter.mpr ⟨ht,hn⟩⟩
    have := (card_le_card hc).trans card_le_two
    omega
  obtain ⟨z,hz⟩ := hu
  let C := cut B (ev z)
  have hA : finrank ℝ L ≤ finrank ℝ A+1 := lower _ _
  have hB : finrank ℝ A ≤ finrank ℝ B+1 := lower _ _
  have hC : finrank ℝ B ≤ finrank ℝ C+1 := lower _ _
  have hn : C ≠ ⊥ := by
    intro h
    have : finrank ℝ C = 0 := Submodule.finrank_eq_zero.mpr h
    omega
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have he : ∃ t ∈ T, v t ≠ 0 := by
    by_contra! h
    exact hv' (D.faithful v hv.1.1.1 h)
  obtain ⟨t,ht',hvt⟩ := he
  have hv₁ : v i = 0 := hv.1.1.2
  have hv₂ : v j = 0 := hv.1.2
  have hv₃ : v z = 0 := hv.2
  have htU : t ∈ U := mem_filter.mpr ⟨ht',fun h => hvt (h ▸ hv₁),fun h => hvt (h ▸ hv₂)⟩
  let g := (v t)⁻¹ • v
  have hg : g ∈ L := L.smul_mem _ hv.1.1.1
  have hgz : g z = 0 := by simp [g,hv₃]
  have hgt : g t = 1 := by simp [g,hvt]
  let w := D.w i j
  obtain ⟨hw,hwi,hwj,hw'⟩ := D.edge i hi j hj
  have hp (a) (ha : a ∈ U) : 0 < w a := by
    obtain ⟨ha,hi',hj'⟩ := mem_filter.mp ha
    exact hw' _ ha hi' hj'
  let q := fun a => g a/w a
  obtain ⟨a,ha,ha'⟩ := exists_min_image U q ⟨z,hz⟩
  obtain ⟨b,hb,hb'⟩ := exists_max_image U q ⟨z,hz⟩
  have hab : q a < q b := by
    apply lt_of_le_of_lt (ha' _ hz)
    apply lt_of_lt_of_le _ (hb' _ htU)
    simp only [q,hgz,hgt,zero_div]
    exact div_pos one_pos (hp _ htU)
  have ha₀ := mem_filter.mp ha
  have hb₀ := mem_filter.mp hb
  have hq (u) (hu : u ∈ U) : q u * w u = g u := div_mul_cancel₀ _ (hp u hu).ne'
  have hgi : g i = 0 := by simp [g,hv₁]
  have hgj : g j = 0 := by simp [g,hv₂]
  change w ∈ L at hw
  change w i = 0 at hwi
  change w j = 0 at hwj
  have hn₁ (u) (hu' : u ∈ T) : 0 ≤ (g - q a • w) u := by
    by_cases hui : u = i
    · simp [hui,hwi,hgi]
    by_cases huj : u = j
    · simp [huj,hwj,hgj]
    have hh : u ∈ U := mem_filter.mpr ⟨hu',hui,huj⟩
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (ha' u hh) (hp _ hh).le).trans_eq (hq u hh))
  have hn₂ (u) (hu' : u ∈ T) : 0 ≤ (q b • w - g) u := by
    by_cases hui : u = i
    · simp [hui,hwi,hgi]
    by_cases huj : u = j
    · simp [huj,hwj,hgj]
    have hh : u ∈ U := mem_filter.mpr ⟨hu',hui,huj⟩
    exact sub_nonneg.mpr ((hq u hh).symm.trans_le
      (mul_le_mul_of_nonneg_right (hb' u hh) (hp _ hh).le))
  obtain ⟨F,hF,hFi,hFj,_,hFb⟩ := D.support_face hi hj (L.sub_mem hg (L.smul_mem (q a) hw))
    hn₁ (by simp [hwi,hgi]) (by simp [hwj,hgj]) ha₀.1 ha₀.2.1 ha₀.2.2
    (sub_eq_zero.mpr (hq _ ha).symm) hb₀.1
    (sub_pos.mpr ((mul_lt_mul_of_pos_right hab (hp _ hb)).trans_eq (hq _ hb)))
  obtain ⟨G,hG,hGi,hGj,hGb,_⟩ := D.support_face hi hj (L.sub_mem (L.smul_mem (q b) hw) hg)
    hn₂ (by simp [hwi,hgi]) (by simp [hwj,hgj]) hb₀.1 hb₀.2.1 hb₀.2.2
    (sub_eq_zero.mpr (hq _ hb)) ha₀.1
    (sub_pos.mpr ((hq _ ha).symm.trans_lt (mul_lt_mul_of_pos_right hab (hp _ ha))))
  exact one_lt_card.mpr ⟨F,mem_filter.mpr ⟨hF,hFi,hFj⟩,G,
    mem_filter.mpr ⟨hG,hGi,hGj⟩,fun he => hFb (he.symm ▸ hGb)⟩

end Frame

end Liu.Link.HullGraph

/-! ## MiddleFaces — Counting intermediate vertices by height with multiplicity at most two -/
namespace Liu.Link.HullGraph
open Module Finset
variable {α β : Type} {L : Submodule ℝ (α → ℝ)} [FiniteDimensional ℝ L]
variable {f g y : α → ℝ} {T : Finset α} {i j : α}

variable {N : α → Finset α} {F G : Finset α}
namespace Frame
variable (D : Frame T L N)
include D

def middle (D : Frame T L N) (F : Finset α) :=
  F.filter fun i => (∃ a ∈ F, D.x a < D.x i) ∧ (∃ b ∈ F, D.x i < D.x b)

theorem middle_sub (h : F ⊆ G) : D.middle F ⊆ D.middle G := by
  intro i hi
  obtain ⟨hi,⟨a,ha,h₁⟩,b,hb,h₂⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h hi,⟨a,h ha,h₁⟩,b,h hb,h₂⟩

theorem mid_card (hs : F ⊆ T) (hf : 2 ≤ F.card) : (D.middle F).card+2 = F.card := by
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hf
  obtain ⟨a,ha,ha'⟩ := exists_min_image F D.x ⟨p,hp⟩
  obtain ⟨b,hb,hb'⟩ := exists_max_image F D.x ⟨p,hp⟩
  have hne : b ≠ a := by
    intro h
    subst b
    exact hpq (D.inject (hs hp) (hs hq) (le_antisymm
      ((hb' p hp).trans (ha' q hq)) ((hb' q hq).trans (ha' p hp))))
  have he : D.middle F = (F.erase a).erase b := by
    ext v
    simp only [middle,mem_filter,mem_erase]
    constructor
    · rintro ⟨hv,⟨s,hs,hs'⟩,t,ht,ht'⟩
      exact ⟨fun h => (hb' t ht).not_gt (h ▸ ht'),fun h => (ha' s hs).not_gt (h ▸ hs'),hv⟩
    rintro ⟨h₁,h₂,hv⟩
    exact ⟨hv,⟨a,ha,lt_of_le_of_ne (ha' _ hv) fun h => h₂ (D.inject (hs hv) (hs ha) h.symm)⟩,
      b,hb,lt_of_le_of_ne (hb' _ hv) fun h => h₁ (D.inject (hs hv) (hs hb) h)⟩
  rw [he,card_erase_of_mem (mem_erase.mpr ⟨hne,hb⟩),card_erase_of_mem ha]
  omega

theorem mid_form (hF : F ∈ D.faces) (hG : G ∈ D.faces) (h : F ≠ G)
    (hi : i ∈ D.middle F) (hf : Support T L F f) (hg : Support T L G g) :
    ∃ φ : Form α, φ (D.height i) = 0 ∧ φ f = 0 ∧ 0 < φ g ∧
      ∀ w : α → ℝ, (∀ t ∈ T, 0 ≤ w t) → 0 ≤ φ w := by
  have hw : ∃ z ∈ F, z ∉ G := by
    by_contra! hh
    exact h (D.maximal hF hG fun z hz => hh z hz)
  obtain ⟨z,hz,hz'⟩ := hw
  obtain ⟨hi,⟨a,ha,ha'⟩,b,hb,hb'⟩ := mem_filter.mp hi
  have hp := hg.pos z (hf.sub hz) hz'
  rcases lt_trichotomy (D.x z) (D.x i) with h|h|h
  · let s := D.x b - D.x i
    let t := D.x i - D.x z
    have hs : 0 < s := sub_pos.mpr hb'
    have ht : 0 < t := sub_pos.mpr h
    refine ⟨s • ev z + t • ev b,?_,?_,?_,?_⟩
    · change s * D.height i z + t * D.height i b = 0
      rw [D.height_at (hf.sub hz), D.height_at (hf.sub hb)]
      unfold s t; ring
    · change s * f z + t * f b = 0
      simp [hf.zero _ hz,hf.zero _ hb]
    · exact add_pos_of_pos_of_nonneg (mul_pos hs hp) (mul_nonneg ht.le (hg.nn (hf.sub hb)))
    exact fun w hw => add_nonneg (mul_nonneg hs.le (hw _ (hf.sub hz)))
      (mul_nonneg ht.le (hw _ (hf.sub hb)))
  · exact ⟨ev z,(D.height_at (hf.sub hz) i).trans (sub_eq_zero.mpr h),hf.zero _ hz,hp,
      fun w hw => hw z (hf.sub hz)⟩
  let s := D.x i - D.x a
  let t := D.x z - D.x i
  have hs : 0 < s := sub_pos.mpr ha'
  have ht : 0 < t := sub_pos.mpr h
  refine ⟨s • ev z + t • ev a,?_,?_,?_,?_⟩
  · change s * D.height i z + t * D.height i a = 0
    rw [D.height_at (hf.sub hz), D.height_at (hf.sub ha)]
    unfold s t; ring
  · change s * f z + t * f a = 0
    simp [hf.zero _ hz,hf.zero _ ha]
  · exact add_pos_of_pos_of_nonneg (mul_pos hs hp) (mul_nonneg ht.le (hg.nn (hf.sub ha)))
  exact fun w hw => add_nonneg (mul_nonneg hs.le (hw _ (hf.sub hz)))
    (mul_nonneg ht.le (hw _ (hf.sub ha)))

theorem mid_degree (hi : i ∈ D.middle T) :
    (D.faces.filter fun F => i ∈ D.middle F).card ≤ 2 := by
  obtain ⟨hi,⟨a,ha,ha'⟩,_⟩ := mem_filter.mp hi
  have hne : D.height i ≠ 0 := by
    intro he
    exact D.height_ne hi ha (fun h => ha'.ne (congrArg D.x h)) (by rw [he]; rfl)
  choose! w hw using fun F (h : F ∈ D.faces) => (D.face_info h).2.1
  apply at_most_two (L := cut L (ev i)) (w := w) (y := D.height i)
    (.inr ⟨by have := D.rank; have := D.rank_at hi; omega,D.height_mem hi,hne⟩)
  · intro F hF
    obtain ⟨hF,hm⟩ := mem_filter.mp hF
    exact ⟨(hw F hF).mem,(hw F hF).zero _ (mem_filter.mp hm).1⟩
  intro F hF G hG h
  obtain ⟨hF,hiF⟩ := mem_filter.mp hF
  obtain ⟨hG,_⟩ := mem_filter.mp hG
  obtain ⟨φ,h₁,h₂,h₃,h₄⟩ := D.mid_form hF hG h hiF (hw F hF) (hw G hG)
  exact ⟨φ,h₁,h₂,h₃,fun H hH => h₄ (w H) fun _ ht => (hw H (mem_filter.mp hH).1).nn ht⟩

end Frame

end Liu.Link.HullGraph

/-! ## HullCount — Edge bound for hull graphs with the deficit of each face retained -/
namespace Liu.Link.HullGraph
open Module Finset
variable {α β : Type} {L : Submodule ℝ (α → ℝ)} [FiniteDimensional ℝ L]
variable {f g y : α → ℝ} {T : Finset α} {i j : α}

omit [FiniteDimensional ℝ L] in
theorem card_filter_nat (A : Finset β) (P : β → Prop) [DecidablePred P] :
    (A.filter P).card = ∑ i ∈ A, if P i then 1 else 0 := by
  rw [← sum_filter]; simp

variable {N : α → Finset α} {F G : Finset α}
namespace Frame
variable (D : Frame T L N)
include D

theorem mid_sum :
    ∑ F ∈ D.faces, (D.middle F).card ≤ 2*(D.middle T).card := by
  calc
    _ = ∑ F ∈ D.faces, ∑ i ∈ D.middle T, if i ∈ D.middle F then 1 else 0 := by
      refine sum_congr rfl fun F hF => ?_
      rw [← card_filter_nat,filter_mem_eq_inter,inter_eq_right.mpr (D.middle_sub (D.face_info hF).1)]
    _ ≤ _ := by
      rw [sum_comm]
      apply le_trans (b := ∑ _ ∈ D.middle T, 2)
      · exact sum_le_sum fun i hi => by rw [← card_filter_nat]; exact D.mid_degree hi
      simp [mul_comm]

def boundary (N : α → Finset α) (F : Finset α) :=
  ∑ i ∈ F, ((N i).filter fun j => j ∈ F).card

theorem boundary_le (hF : F ∈ D.faces) :
    boundary N F ≤ 2*F.card := by
  obtain ⟨hs,⟨f,hf⟩,_⟩ := D.face_info hF
  apply le_trans (b := ∑ _ ∈ F, 2)
  · refine sum_le_sum fun i hi => D.degree (hs hi) (filter_subset ..) (.inr ?_)
    exact ⟨f,⟨hf.mem,hf.zero i hi⟩,hf.ne,fun j hj => hf.zero _ (mem_filter.mp hj).2⟩
  simp [mul_comm]

theorem mid_large (hF : F ∈ D.faces) : 2*F.card ≤ 6*(D.middle F).card := by
  obtain ⟨hs,_,a,ha,b,hab,hb,z,hz,hza,hzb⟩ := D.face_info hF
  have ht : 2 < F.card := two_lt_card.mpr
    ⟨z,hz,a,ha,b,hb,hza,hzb,D.ne a (hs ha) b hab⟩
  have := D.mid_card hs ht.le
  omega

theorem incident_sum :
    ∑ i ∈ T, ∑ j ∈ N i, (D.incident i j).card = ∑ F ∈ D.faces, boundary N F := by
  simp only [incident,card_filter_nat]
  rw [show (∑ i ∈ T, ∑ j ∈ N i, ∑ F ∈ D.faces, if i ∈ F ∧ j ∈ F then 1 else 0) =
      ∑ i ∈ T, ∑ F ∈ D.faces, ∑ j ∈ N i, if i ∈ F ∧ j ∈ F then 1 else 0 from
        sum_congr rfl fun _ _ => sum_comm,sum_comm]
  refine sum_congr rfl fun F hF => ?_
  unfold boundary
  have hin : T ∩ F = F := inter_eq_right.mpr (D.face_info hF).1
  have hs : T.filter (fun i => i ∈ F) = F := by rw [filter_mem_eq_inter,hin]
  calc
    _ = ∑ i ∈ T, if i ∈ F then ((N i).filter fun j => j ∈ F).card else 0 := by
      refine sum_congr rfl fun i hi => ?_
      by_cases h : i ∈ F <;> simp [h,card_filter_nat]
    _ = _ := by rw [← sum_filter, hs]

def slack (D : Frame T L N) (F : Finset α) :=
  6*(D.middle F).card - boundary N F

theorem refined_count (hr : 4 ≤ finrank ℝ L) (ht : 3 ≤ T.card) :
    2*(∑ i ∈ T, (N i).card) + ∑ F ∈ D.faces, D.slack F ≤ 12*(T.card-2) := by
  have h₁ : 2*(∑ i ∈ T, (N i).card) ≤ ∑ F ∈ D.faces, boundary N F := by
    rw [← D.incident_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    apply le_trans (b := ∑ _ ∈ N i, 2)
    · simp [mul_comm]
    exact sum_le_sum fun j hj => D.two_faces hr ht hi hj
  apply (Nat.add_le_add_right h₁ _).trans
  rw [← sum_add_distrib]
  calc
    _ = ∑ F ∈ D.faces, 6*(D.middle F).card := by
      exact sum_congr rfl fun F hF => Nat.add_sub_of_le ((D.boundary_le hF).trans (D.mid_large hF))
    _ ≤ _ := by
      rw [← mul_sum]
      have := D.mid_sum
      have := D.mid_card (Finset.Subset.refl _) (by omega : 2 ≤ T.card)
      omega

theorem count (ht : 3 ≤ T.card) :
    (∑ i ∈ T, (N i).card) ≤ 6*T.card - 12 := by
  by_cases hr : 4 ≤ finrank ℝ L
  · have := D.refined_count hr ht
    omega
  have he : ∑ i ∈ T, (N i).card ≤ ∑ _ ∈ T, 2 :=
    sum_le_sum fun i hi => D.degree hi (Finset.Subset.refl _) (.inl (by omega))
  rw [sum_const,smul_eq_mul] at he
  omega

end Frame

end Liu.Link.HullGraph

/-! ## RayEdges — At most 3k−6 edges for separated weighted directions -/
namespace Liu.Link.HullGraph
open Module Finset
variable {α β : Type} {L : Submodule ℝ (α → ℝ)} [FiniteDimensional ℝ L]
variable {f g y : α → ℝ} {T : Finset α} {i j : α}

omit [FiniteDimensional ℝ L] in
theorem avoid (I : Finset β) (φ : β → Form α) (h : ∀ i ∈ I, ∃ f ∈ L, φ i f ≠ 0) :
    ∃ x ∈ L, ∀ i ∈ I, φ i x ≠ 0 := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, L.zero_mem, by simp⟩
  | @insert a I _ ih =>
    obtain ⟨x,hx,hx'⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    obtain ⟨y,hy,hy'⟩ := h a (mem_insert_self ..)
    let q := fun i => -φ i x / φ i y
    obtain ⟨t,ht⟩ := ((insert a I).image q).exists_notMem
    refine ⟨x+t • y,L.add_mem hx (L.smul_mem _ hy),?_⟩
    intro i hi he
    rw [map_add,map_smul,smul_eq_mul] at he
    by_cases hh : φ i y = 0
    · rw [hh,mul_zero,add_zero] at he
      rcases mem_insert.mp hi with rfl|hi
      · exact hy' hh
      exact hx' i hi he
    exact ht (mem_image.mpr ⟨i,hi,(div_eq_iff hh).mpr (by linarith)⟩)

open Oler Graph
variable {X S : Finset Space} {p : Space}

def project (S : Finset Space) (p : Space) : (ℝ × Space) →ₗ[ℝ] (Space → ℝ) where
  toFun a z := if z ∈ S then a.1 + ⟪a.2,ray p z⟫ else 0
  map_add' a b := by
    ext z
    simp only [Prod.fst_add,Prod.snd_add,inner_add_left,Pi.add_apply]
    split <;> ring
  map_smul' a b := by
    ext z
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply]
    split <;> ring

theorem project_apply {a : ℝ} {v z : Space} (hz : z ∈ S) :
    project S p (a,v) z = a+⟪v,ray p z⟫ := ite_eq_left hz

def witness (S : Finset Space) (p i j : Space) :=
  project S p (1+⟪ray p i, ray p j⟫, -(ray p i+ray p j))

theorem to_frame (hx : UnitSet X) (hp : p ∈ X) (hS : S ⊆ weighted X p) :
    Nonempty (Frame S (project S p).range (linked p S)) := by
  let pairs := (S ×ˢ S).filter fun ij => ij.1 ≠ ij.2
  let φ := fun ij : Space × Space => ev ij.1 - ev ij.2
  have h (ij) (hij : ij ∈ pairs) : ∃ f ∈ (project S p).range, φ ij f ≠ 0 := by
    obtain ⟨hm,hne⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp hm
    refine ⟨_,LinearMap.mem_range_self (project S p) (0,ray p ij.1),?_⟩
    change project S p (0,ray p ij.1) ij.1 - project S p (0,ray p ij.1) ij.2 ≠ 0
    rw [project_apply hi,project_apply hj,real_inner_self_eq_norm_sq,ray_unit (hS hi)]
    linarith [Graph.scalar hx hp (hS hi) (hS hj) hne]
  obtain ⟨x,hx',ht⟩ := avoid pairs φ h
  refine ⟨⟨?_,?_,_,LinearMap.mem_range_self (project S p) (1,0),?_,x,hx',?_,?_,?_,
    witness S p,?_⟩⟩
  · apply (project S p).finrank_range_le.trans
    rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  · rintro _ ⟨a,rfl⟩ h
    ext i
    by_cases hi : i ∈ S
    · exact h i hi
    simp [project,hi]
  · intro i hi; simp [project_apply hi]
  · intro i hi j hj he
    by_contra hn
    exact ht (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hn⟩) (sub_eq_zero.mpr he)
  · intro i _ j hj
    exact (mem_erase.mp (mem_filter.mp hj).1).2
  · intro i _ j hj
    exact (mem_erase.mp (mem_filter.mp hj).1).1.symm
  intro i hi j hj
  obtain ⟨hj,hij⟩ := mem_filter.mp hj
  obtain ⟨_,hj⟩ := mem_erase.mp hj
  refine ⟨LinearMap.mem_range_self _ _,?_,?_,?_⟩
  · rw [witness,project_apply hi,inner_neg_left,inner_add_left,real_inner_self_eq_norm_sq,
      ray_unit (hS hi),real_inner_comm (ray p i) (ray p j)]
    ring
  · rw [witness,project_apply hj,inner_neg_left,inner_add_left,real_inner_self_eq_norm_sq,
      ray_unit (hS hj)]
    ring
  intro z hz hzi hzj
  rw [witness,project_apply hz,inner_neg_left,inner_add_left]
  have h₁ := Graph.scalar hx hp (hS hi) (hS hz) hzi.symm
  have h₂ := Graph.scalar hx hp (hS hj) (hS hz) hzj.symm
  unfold Graph.adjacent at hij
  linarith only [h₁,h₂,hij,cos68]

theorem edges_3k (hx : UnitSet X) (hp : p ∈ X) (hS : S ⊆ weighted X p) (ht : 3 ≤ S.card) :
    totalDegree p S ≤ 2*(3*(S.card:ℝ)-6) := by
  obtain ⟨D⟩ := to_frame hx hp hS
  have h : (↑(∑ i ∈ S, (linked p S i).card) : ℝ) ≤ 6*(S.card:ℝ)-12 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show (∑ i ∈ S, (linked p S i).card) + 12 ≤ 6*S.card from by
      have := D.count ht; omega)
  rw [Nat.cast_sum] at h
  unfold totalDegree
  linarith

theorem sparse (hx : UnitSet X) (hp : p ∈ X) (hS : S ⊆ weighted X p) : Layers.Sparse p S :=
  fun ht => edges_3k hx hp hS (by omega)

end Liu.Link.HullGraph

/-! ## TightEdges — More than 3k−9 edges force at least 2k−8 complete triangular faces -/
namespace Liu.Link.HullGraph
open Module Finset
variable {α β : Type} {L : Submodule ℝ (α → ℝ)} [FiniteDimensional ℝ L]
variable {f g y : α → ℝ} {T : Finset α} {i j : α}

omit [FiniteDimensional ℝ L] in
theorem parity (T : Finset α) (N : α → Finset α) (x : α → ℝ)
    (hs : ∀ i ∈ T, N i ⊆ T) (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j)
    (hn : ∀ i ∈ T, ∀ j ∈ N i, x i ≠ x j) :
    ∃ a, (∑ i ∈ T, (N i).card) = a+a := by
  let f := fun i j => if j ∈ N i ∧ x i < x j then (1:ℕ) else 0
  refine ⟨∑ i ∈ T, ∑ j ∈ T, f i j,?_⟩
  have he : (∑ i ∈ T, ∑ j ∈ T, f j i) = ∑ i ∈ T, ∑ j ∈ T, f i j := sum_comm
  conv_rhs => rhs; rw [← he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have he' : T.filter (· ∈ N i) = N i := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr (hs i hi)]
  conv_lhs => rw [← he',card_filter_nat]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hh : i ∈ N j ↔ j ∈ N i := ⟨hr j hj i hi,hr i hi j hj⟩
  by_cases h : j ∈ N i
  · rcases (hn i hi j h).lt_or_gt with ht|ht
    · simp [f,hh,h,ht,ht.not_gt]
    simp [f,hh,h,ht,ht.not_gt]
  simp [f,hh,h]

variable {N : α → Finset α} {F G : Finset α}
namespace Frame
variable (D : Frame T L N)
include D

def full (D : Frame T L N) := D.faces.filter fun F => F.card = 3 ∧ boundary N F = 6

theorem parity₁ (F : Finset α) (hF : F ⊆ T)
    (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j) : ∃ a, boundary N F = a+a := by
  apply parity F (fun i => (N i).filter (· ∈ F)) D.x
  · exact fun _ _ _ hj => (mem_filter.mp hj).2
  · exact fun i hi j hj hh =>
      mem_filter.mpr ⟨hr i (hF hi) j (hF hj) (mem_filter.mp hh).1,hi⟩
  intro i hi j hj he
  obtain ⟨h,h'⟩ := mem_filter.mp hj
  exact D.ne i (hF hi) j h (D.inject (hF hi) (hF h') he)

theorem crowded (ht : 5 ≤ T.card)
    (hr : ∀ i ∈ T, ∀ j ∈ T, j ∈ N i → i ∈ N j)
    (he : 6*T.card < (∑ i ∈ T, (N i).card) + 18) :
    2*T.card ≤ D.full.card + 8 ∧ ∀ F ∈ D.faces, F.card ≤ 5 := by
  have hd : 4 ≤ finrank ℝ L := by
    by_contra! h
    have hh : ∑ i ∈ T, (N i).card ≤ ∑ _ ∈ T, 2 :=
      sum_le_sum fun i hi => D.degree hi (Finset.Subset.refl _) (.inl (by omega))
    simp only [sum_const,smul_eq_mul] at hh
    omega
  obtain ⟨a,ha⟩ := parity T N D.x D.inside hr
    (fun i hi j hj h => D.ne i hi j hj (D.inject hi (D.inside _ hi hj) h))
  have hb : 2*(∑ i ∈ T, (N i).card) ≤ ∑ F ∈ D.faces, boundary N F := by
    rw [← D.incident_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    apply le_trans (b := ∑ _ ∈ N i, 2)
    · simp [mul_comm]
    exact sum_le_sum fun j hj => D.two_faces hd (by omega) hi hj
  have hc (F) (hf : F ∈ D.faces) : (D.middle F).card+2 = F.card := by
    obtain ⟨hs,_,i,hi,j,hij,hj,_⟩ := D.face_info hf
    exact D.mid_card hs (one_lt_card.mpr ⟨i,hi,j,hj,D.ne _ (hs hi) _ hij⟩)
  constructor
  · have hu : ∑ F ∈ D.faces, boundary N F ≤ 4*(∑ F ∈ D.faces, (D.middle F).card)+2*D.full.card := by
      rw [full,card_filter_nat,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun F hf => ?_
      have := hc F hf
      have := D.boundary_le hf
      have := D.mid_large hf
      obtain ⟨_,hw⟩ := D.parity₁ F (D.face_info hf).1 hr
      split <;> omega
    have := D.mid_sum
    have := D.mid_card (Finset.Subset.refl _) (by omega : 2 ≤ T.card)
    omega
  intro F hf
  have hsl : D.slack F ≤ ∑ G ∈ D.faces, D.slack G :=
    single_le_sum (fun _ _ => Nat.zero_le _) hf
  have := D.refined_count hd (by omega)
  have := hc F hf
  have := D.boundary_le hf
  unfold slack at hsl
  simp only [slack] at *
  omega

end Frame

end Liu.Link.HullGraph
