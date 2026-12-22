module

public import Packing.KernelRows1
public import Packing.KernelRows2
public import Packing.KernelRows3
public import Packing.KernelRows4
public import Packing.KernelRows5
public import Packing.KernelRows6
public import Packing.Arithmetic

/-! ## KernelTable — Reconstruct the local table from 24 independent kernel reductions -/
@[expose] public section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
namespace Liu.Checks
open Rows

private theorem prepend {a n : Nat} {u : Stats} {ns : List (Nat × Nat)} {us : List Stats}
    (h : group a n = some u)
    (t : (ns.mapM fun x => group x.1 x.2) = some us) :
    (((a,n)::ns).mapM fun x => group x.1 x.2) = some (u::us) := by
  rw [List.mapM_cons]
  simp only [h,t]
  rfl

private theorem empty : (([] : List (Nat × Nat)).mapM fun x => group x.1 x.2) =
    some ([] : List Stats) := rfl

theorem local_table : localRows = some published := by
  exact
    (prepend row1
    (prepend row2
    (prepend row3
    (prepend row4
    (prepend row5
    (prepend row6
    (prepend row7
    (prepend row8
    (prepend row9
    (prepend row10
    (prepend row11
    (prepend row12
    (prepend row13
    (prepend row14
    (prepend row15
    (prepend row16
    (prepend row17
    (prepend row18
    (prepend row19
    (prepend row20
    (prepend row21
    (prepend row22
    (prepend row23
    (prepend row24
    empty))))))))))))))))))))))))

end Liu.Checks
end

/-!
## Coverage — Coverage of the local enumeration

Every real weight in an initial interval belongs to an accepted subinterval. A split point can lie
in either child. Both subtrees must pass.
-/
@[expose] public section

namespace Liu.Checks
set_option autoImplicit false

def Covered (cn : Constants) (p : I) (test : Test) (l h : ℚ) : Prop :=
  ∀ m : ℝ, (l : ℝ) ≤ m → m ≤ (h : ℝ) →
    ∃ a b : ℚ, l ≤ a ∧ b ≤ h ∧ (a : ℝ) ≤ m ∧ m ≤ (b : ℝ) ∧
      I.gt (payment cn test a b) p = true

theorem bisect_covers {cn : Constants} {p : I} {test : Test} {fuel : ℕ}
    {l h : ℚ} {v : Stats} (ok : bisect cn p test fuel l h = some v) :
    Covered cn p test l h := by
  induction fuel generalizing l h v with
  | zero => simp [bisect] at ok
  | succ fuel ih =>
    rw [bisect.eq_2] at ok
    dsimp only at ok
    split at ok
    · contradiction
    split at ok
    next hp => exact fun m ml mh => ⟨l,h,le_rfl,le_rfl,ml,mh,hp⟩
    split at ok
    · contradiction
    split at ok
    next _ _ e₁ e₂ =>
      intro m ml mh
      have lh : l ≤ h := Rat.cast_le.mp (ml.trans mh)
      rcases le_total m (((l+h)/2 : ℚ) : ℝ) with hleft|hright
      · obtain ⟨a,b,la,bm,am,mb,passed⟩ := ih e₁ m ml hleft
        exact ⟨a,b,la,bm.trans (by linarith),am,mb,passed⟩
      · obtain ⟨a,b,ma,bh,am,mb,passed⟩ := ih e₂ m hright mh
        exact ⟨a,b,(show l ≤ (l+h)/2 by linarith).trans ma,bh,am,mb,passed⟩
    · contradiction

private theorem member_success {α β : Type} {f : α → Option β}
    {xs : List α} {ys : List β} (h : xs.mapM f = some ys)
    {x : α} (hx : x ∈ xs) : ∃ v, f x = some v := by
  obtain ⟨hlen,hget⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp h)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨_,hget i hi (by omega)⟩

theorem local_coverage {n last : ℕ} (hg : (n,last) ∈ groups) {j : Job} (hj : j ∈ jobs n) :
    Covered (constants n last) (target n) j.test j.l j.h := by
  have ht : (groups.mapM fun x => group x.1 x.2) = some published := local_table
  obtain ⟨v,hv⟩ := member_success ht hg
  change group n last = some v at hv
  unfold group at hv
  simp only [bind, Option.bind_eq_some_iff] at hv
  obtain ⟨_,h,_⟩ := hv
  obtain ⟨_,ok⟩ := member_success h hj
  exact bisect_covers ok

end Liu.Checks
end
