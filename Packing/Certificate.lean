module

public import Std

/-!
# Integer certificates for Section 12

U is 10^8, P is 1000p, H is four times the additional deficit and L is the diameter bound scaled by
U³. The test clears denominators using 400000 n L(a) L(d) U². Positivity of L justifies
interpreting truncated natural subtraction as rational subtraction.
-/
@[expose] public section
set_option autoImplicit false
namespace Liu.B.Cert
def U : Nat := 100000000
def cbr (m : Nat) : Nat :=
  let u := m*10^21
  ((List.range 31).foldl (fun (p : Nat × Nat) _ =>
    let mid := (p.1 + p.2)/2
    if mid^3 ≤ u then (mid,p.2) else (p.1,mid)) (0,10^9)).1
def P (n : Nat) : Nat := if n ≤ 12 then 0 else if n ≤ 16 then 3 else if n = 17 then 6 else 8
def H (n j : Nat) : Nat := if 2 ≤ j then j*(35-2*n) else 0
def L (n a : Nat) : Nat :=
  let w := a+4500000
  n*U^3 - (w^3+257000000*w^2+630000000000000000000000)
def M (n a : Nat) : Nat := min (P n*L n a) (62*U^3)
def good (n j a d y : Nat) : Bool :=
  decide (n*U^3 < (a+90400000)^3) ||
  (decide (0 < L n d) && decide (0 < L n a) &&
   decide ((480*n+147600*j)*L n a*L n d*U^2 <
     400*(n-j)*M n a*n*L n d*U^2 +
     480*y^2*(P n*L n d-M n d)*n*L n a + 3594*H n j*n*L n a*L n d*U^2))
def line (j : Nat) : Bool :=
  let a := cbr (1000*j-368)
  let y := cbr (1000*j)
  decide (a^3 + 368000000000000000000000 ≤ j*U^3) &&
    decide (j*U^3 ≤ (a+1)^3 + 368000000000000000000000) &&
    decide (y^3 ≤ j*U^3) &&
    (List.range' (max 13 j) (250-max 13 j)).all fun n => good n j a (a+1) y

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000

private theorem join {s m n : Nat} (h : (List.range' s m).all line = true)
    (h' : (List.range' (s+m) n).all line = true) : (List.range' s (m+n)).all line = true := by
  rw [← List.range'_append_1,List.all_append,h,h']
  rfl

private theorem batch1 : (List.range' 1 20).all line = true := by decide +kernel
private theorem batch21 : (List.range' 21 20).all line = true := by decide +kernel
private theorem batch41 : (List.range' 41 20).all line = true := by decide +kernel
private theorem batch61 : (List.range' 61 20).all line = true := by decide +kernel
private theorem batch81 : (List.range' 81 20).all line = true := by decide +kernel
private theorem batch101 : (List.range' 101 20).all line = true := by decide +kernel
private theorem batch121 : (List.range' 121 20).all line = true := by decide +kernel
private theorem batch141 : (List.range' 141 20).all line = true := by decide +kernel
private theorem batch161 : (List.range' 161 20).all line = true := by decide +kernel
private theorem batch181 : (List.range' 181 20).all line = true := by decide +kernel
private theorem batch201 : (List.range' 201 20).all line = true := by decide +kernel
private theorem batch221 : (List.range' 221 20).all line = true := by decide +kernel
private theorem batch241 : (List.range' 241 9).all line = true := by decide +kernel

/-- All pairs with 13 ≤ n < 250 and 1 ≤ j ≤ n. -/
theorem checked : (List.range' 1 249).all line = true :=
  join (s := 1) (m := 20) (n := 229) batch1 (
  join (s := 21) (m := 20) (n := 209) batch21 (
  join (s := 41) (m := 20) (n := 189) batch41 (
  join (s := 61) (m := 20) (n := 169) batch61 (
  join (s := 81) (m := 20) (n := 149) batch81 (
  join (s := 101) (m := 20) (n := 129) batch101 (
  join (s := 121) (m := 20) (n := 109) batch121 (
  join (s := 141) (m := 20) (n := 89) batch141 (
  join (s := 161) (m := 20) (n := 69) batch161 (
  join (s := 181) (m := 20) (n := 49) batch181 (
  join (s := 201) (m := 20) (n := 29) batch201 (
  join (s := 221) (m := 20) (n := 9) batch221 (
  batch241))))))))))))

end Liu.B.Cert
