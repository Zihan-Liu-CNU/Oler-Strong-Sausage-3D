module

public import Std

/-!
# Fixed-point interval arithmetic for Section 13

The loops mirror the Theorem B checks in verify_packing.py. A strict comparison requires two valid,
disjoint intervals. Invalid denominators, negative radicands and failed domain checks cause
rejection. See Coverage.lean for the kernel certificates and Conclusion.lean for the independent
real inequality (12.7).
-/

@[expose] public section

namespace Liu.Checks
set_option autoImplicit false

def D : Int := 10^22

structure I where
  lo : Int
  hi : Int
  valid : Bool
  deriving Repr, DecidableEq

namespace I

def make (a b : Int) (ok : Bool := true) : I := ⟨a, b, ok && decide (a ≤ b)⟩
def guardBy (x : I) (ok : Bool) : I := { x with valid := x.valid && ok }
def ofN (n : Nat) : I := make (D * n) (D * n)
def ofQ (q : Rat) : I :=
  let a := q.num * D
  make (a / q.den) (-((-a) / q.den))

instance (n : Nat) : OfNat I n := ⟨ofN n⟩
instance : OfScientific I := ⟨fun m s e => ofQ (OfScientific.ofScientific m s e : Rat)⟩
instance : Add I := ⟨fun x y => make (x.lo+y.lo) (x.hi+y.hi) (x.valid && y.valid)⟩
instance : Neg I := ⟨fun x => make (-x.hi) (-x.lo) x.valid⟩
instance : Sub I := ⟨fun x y => x + -y⟩

-- Int.ediv rounds down for positive divisors. Negate the floor of the negated ratio for an upper bound.
def mul (x y : I) : I :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  let l := min (min a b) (min c d)
  let h := max (max a b) (max c d)
  make (l / D) (-((-h) / D)) (x.valid && y.valid)

instance : Mul I := ⟨mul⟩
def invPos (x : I) : I :=
  make (D*D / x.hi) (-((-D*D) / x.lo)) (x.valid && decide (0 < x.lo))
instance : Div I := ⟨fun x y => x * invPos y⟩
def pow (x : I) : Nat → I
  | 0 => (1 : I).guardBy x.valid
  | n+1 => pow x n * x
instance : Pow I Nat := ⟨pow⟩

def mn (x y : I) : I := make (min x.lo y.lo) (min x.hi y.hi) (x.valid && y.valid)
def mx (x y : I) : I := make (max x.lo y.lo) (max x.hi y.hi) (x.valid && y.valid)
def hull (x y : I) : I := make x.lo y.hi (x.valid && y.valid)
def gt (x y : I) : Bool := x.valid && y.valid && decide (x.lo > y.hi)
def millionths (x : I) : Int := x.lo * 1000000 / D

def root (x : I) : I :=
  let a := x.lo * D
  let b := x.hi * D
  let l : Int := Nat.sqrt a.toNat
  let h : Int := Nat.sqrt b.toNat + 1
  make l h (x.valid && decide (0 ≤ a ∧ l^2 ≤ a ∧ b < h^2))

-- Find the floor of the cube root by bisection. The function cb checks the cubes of both endpoints.
def cubeSearch (u : Nat) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | fuel+1, l, h =>
    if h ≤ l+1 then l else
    let z := (l+h)/2
    if z^3 ≤ u then cubeSearch u fuel z h else cubeSearch u fuel l z

def cb (x : I) : I :=
  let a := x.lo * D * D
  let b := x.hi * D * D
  let l : Int := cubeSearch a.toNat 90 0 (1000*D.toNat)
  let h : Int := cubeSearch b.toNat 90 0 (1000*D.toNat) + 1
  make l h (x.valid && decide (0 ≤ a ∧ l^3 ≤ a ∧ b < h^3))

def atan (x : I) : I :=
  let t := (List.range 3).foldl (fun u _ => u / (1 + root (1+u*u))) x
  let s := -(t*t)
  let v := (List.range 16).reverse.foldl (fun v j => v*s + 1/ofN (2*j+1)) (0 : I)
  let e := (D+5^33-1)/5^33
  8 * (v*t + make (-e) e (decide (max t.lo.natAbs t.hi.natAbs * 5 ≤ D.toNat)))

def acos (z : I) : I := 2 * atan (root ((1-z)/(1+z)))

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def cosine (t : I) : I :=
  let v := (List.range 11).foldl (fun v i =>
    let a := t^(2*i) / ofN (fact (2*i))
    if i%2 == 0 then v+a else v-a) (0 : I)
  v + make (-(ofQ (1 / (fact 22 : Rat))).hi) 0 (gt t 0 && gt 1 t)
end I

open I
def pi := 4 * atan 1
def rt2 := root 2
def rt3 := root 3
def R := rt2 / 2
def rStar := 1 / root (pi*rt2)
def omega0 := 3 * acos (1/3) - pi
def b := (6*omega0-pi)/(3*(4*pi-20*omega0))
def A := 1+12*b
def c : I := 0.521
def theta := 34*pi/180
def t := cosine theta
def q := root (1-t*t)
def ac := 2*pi*(1-R)

def radTest (n : Nat) (v : Rat) : I :=
  rt2*pi*(ofQ v)^2*(ofN (n-1)+4*ofQ v/3)-ofN n

def endpoints (n : Nat) : Rat × Rat :=
  (List.range 43).foldl (fun p _ =>
    let m := (p.1+p.2)/2
    if gt (radTest n m) 0 then (p.1,m) else (m,p.2)) ((0.47,0.50) : Rat × Rat)

/-- Rational bisection followed by strict interval sign tests at both endpoints. Zero denotes the limiting radius. -/
def radius (n : Nat) : I :=
  if n == 0 then rStar else
  let pair := endpoints n
  (hull (ofQ pair.1) (ofQ pair.2)).guardBy
    (gt 0 (radTest n pair.1) && gt (radTest n pair.2) 0)

def fluxPiece (i : Nat) : Bool :=
  let r := rStar+(0.496-rStar)*hull (ofQ ((i : Rat)/800)) (ofQ (((i+1 : Nat) : Rat)/800))
  let a := rt2*pi*r^2
  let field := fun x : I => a*(x-4*r*x/(3*root (1-x*x)))-(A-a)*(1-x)+2*b
  let tR := root (1-2*r*r)
  let lam := (1-c-2*b/(A-a))/root (1-c*c)
  let tilt := acos c - atan lam
  gt (field c) 0 && gt (field R) 0.0200 && gt 0.023 (field R) &&
  gt tR R && gt 0.76 tR && gt 0 (A-4*a*r/(3*(root (1-R*R))^3)+0.34) &&
  gt 0 (field tR+(A-2*pi/3)*(0.76-tR)) && gt lam 0 &&
  gt (pi/4) tilt && gt tilt 0.670 && gt 0 (R*field R-(1-R^2)*0.34)

def flux : Bool :=
  let u := rt3/pi
  let gam := fun l : I => pi*rt2*l*(2-l*l)/12-A*(1-l*R)+2*b*(1.26-l)/0.26
  gt (rt2*pi*u*u*(1+4*u/3)) 2 && gt (rStar*rStar) (R*R-1.10^2/4) &&
  gt (A-pi*rt2*0.496^2-2*b) 0 && gt (1.07418-3*0.05514-7*0.425*0.26) 0 &&
  gt b 0.03594 && gt 0.035942 b && gt ((2*pi/3-A)/(4*pi*R^2)) 0.1055 &&
  gt rStar 0.4744249 && gt 0.474425 rStar &&
  decide (((0.6 : Rat)^3*4-12*0.1^2*1.7)/3 = 0.22) &&
  gt ((6*0.22)^2) (1.2^3) && gt 0.368 (1-4*rStar/3) &&
  gt (4*pi*rt2/3) (1.809^3) && gt (1.809*(0.5-rStar)) 0.045 &&
  gt (3*1.809*rStar) 2.57 && gt (4*rStar/3) 0.63 &&
  (List.range 800).all fluxPiece && gt (2*pi/3) A && gt (1.10*R) 0.76 &&
  gt 0.004 (gam 1-0.0200) && gt (gam 1.10-gam 1) 0.01 && gt (rStar*rStar) (1/6)

def lens (z : I) : I :=
  let h := acos (t/q*root ((1-z)/(1+z)))
  let x := (1+z)/2*(1-(t/q)^2*(1-z)/(1+z))
  4*(pi/2-acos (root x)-t*h)

def geometry : Bool :=
  let u := 1-1/(2*(1.26 : I)^2)
  let v := 2*t*t-1
  gt (t*t) u && gt ((1+2*v)/3) (u*u) &&
  [u,v].all (fun j => [u,v].all fun k =>
    gt 0.64 ((u-j*k)/root ((1-j*j)*(1-k*k)))) &&
  gt (acos 0.64) (pi/4) && gt (2*pi*(1-t)) 1.07418 && gt 0.05514 (lens 0.5) &&
  gt (0.26*0.425) (lens 0.63-lens 0.5) &&
  gt 0.425 (2*root (1-2*t*t/(1+u))/root (1-u*u)/4) && gt 0.25 (1/(2*1.26^3))

def geometryExtra : Bool :=
  let v := 2*t*t-1
  let sep := acos (1-1/(2*1.26^2))
  gt (1-(cosine 0.670)^2) (0.62^2) && gt ((12*b-0.029)*0.62/4) 0.062 &&
  gt (R^2-rStar^2) 0 && gt (0.55^2) (R^2-rStar^2) &&
  gt (2*(cosine (33*pi/180))^2-1) (0.55*R) && gt sep (46*pi/180) &&
  gt (pi/3-0.24) 0 && gt (0.24*root (1-0.63^2)) 0.13 && gt sep (pi/3-0.24) &&
  gt (1-R) 0.25 && gt 0.486 (radius 8) &&
  gt (2*pi/3-4*pi*rt2*0.486^3/(3*R^3)) 0.13 &&
  gt ((1-0.486/rt3)/1.065^2) 0.5 && gt ((1-0.486)/(1.065^2*rt3/2)) 0.5 &&
  gt (0.08*t) 0.065 && gt 4.22 (2*pi*(1-root (1-(5*theta/pi)^2))) &&
  (List.range 4).all fun j =>
    let w := fun i : Nat => if i < j then (0.578 : I) else v
    let x := w 0
    let y := w 1
    let z := w 2
    gt (2*atan (root (1-x*x-y*y-z*z+2*x*y*z)/(1+x+y+z))) 0.44

/-! ## Local lower bounds in Sections 9–11 -/

def target (n : Nat) : I :=
  if n ≤ 12 then 0 else if n ≤ 16 then 0.003 else if n == 17 then 0.006 else 0.008

structure Constants where
  X : I
  Yl : I
  Yh : I
  e : I
  P : I
  F : I
  ok : Bool

def constants (n last : Nat) : Constants :=
  let r := radius n
  let s := radius last
  let a := pi*rt2*r*r
  let e := a-1
  let Y := fun u : I => (2*A*(1-R)-4*b-pi*rt2*u^2*(1-2*u/3))/(4*pi)
  let f := rt2*pi*s*s*(1-4*s/3)-A*(1-R)+2*b
  ⟨(A-a-2*b)/(4*pi*R), Y r, Y s, e, 4*pi*rt2*s^3/3, f,
    gt 0.496 r && s.valid && (decide (n < 13) || (gt 0.369 (ofN n*e) && gt 0.029 e))⟩

def caparea (k : Nat) (m : I) (gap : Nat) : I :=
  let E := if k == 2 then 1 else 3*k-6-gap
  1.07418*ofN k - 0.05514*ofN E - 0.425*0.26*ofN (min (k-1) 7)*(ofN k-m)

def enlarge (s co si : I) : I :=
  let x := 1-s/(2*pi)
  2*pi*(1-x*(co*t+si*q)+root (1-x*x)*(si*t-co*q))

def angles (s : I) : I × I :=
  let ok := gt s (2*pi*(1-t)) && gt (4*pi-s) 0 && gt (2*pi*(1+R*t+R*q)) s
  let U := 4*pi-enlarge s R R
  let bound := 2*pi*(1+q)
  let N := if s.lo < bound.hi then 4*pi-enlarge (mn s bound) 0 1 else (0 : I)
  (U.guardBy ok, N.guardBy ok)

def depth (m : I) : I :=
  if m.hi ≤ 9*D then 0 else
  let l := 1+0.26*(m-9)/3
  let z := l/2*root (1-1/(3*l*l))-1/(rt3*l)*root (1-l*l/4)
  mn 0.065 (mx 0 z)

/-- The right endpoint and both coefficients in (10.5). -/
def isoTerms (s uncut : I) (split : Bool) : I × I × I :=
  let right := if split then
      let h := 2*pi*(1-t)
      (4*pi-enlarge (s-h) R R-ac).guardBy (gt s (2*h))
    else mn ac uncut
  let u := mx right 0
  let x := 1-u/(2*pi)
  let y := root (mx 0 (1-x*x))
  let alpha := mn R (R*(x-y))
  let beta := R*(x+y)
  let G := fun z : I => (1-alpha*z^3)/(root (1-z*z))^3-3*beta/(2*(1-z*z))
  let J := 2*pi*(G R-G (mx 0 alpha))
  (u.guardBy (gt 5 u), (u/R^3-J)/(4*pi), root (mx 0 (2*u*(4*pi-u)))/(4*pi))

inductive Mode where
  | light | two | heavy | split
  deriving DecidableEq, Repr

def Mode.low (m : Mode) : Bool := m == .light || m == .two

structure Test where
  mode : Mode
  k : Nat
  gap : Nat
  interior : Bool
  deriving Repr

/-- Evaluate area and depth at the left endpoint and explicit negative terms at the right endpoint. -/
def payment (cn : Constants) (test : Test) (L H : Rat) : I :=
  let k := test.k
  let l := ofQ L
  let h := ofQ H
  let s := caparea k l test.gap
  let (U,N) := angles s
  let z := if test.interior then (0.13 : I) else 2*depth l
  let score := if test.mode == .two then
      let extra := if k > 2 then 4*pi-U-ac else 2*R*(pi/3-0.24*(2-l))
      cn.X*extra-b*(h-1)+mn 0 cn.Yl*50*pi/180
    else
      let base := b*(12-h)-cn.e
      let (u,j,v) := isoTerms s U (test.mode == .split)
      let ends := mn base (base+cn.P*j+cn.F*v+(z-A)*u/(4*pi))
      if test.mode != .split && decide (U.hi ≥ ac.lo) then
        let val := cn.X*(4*pi-U-ac)-b*(h-1)-mn cn.Yh 0*(2*pi-N)-mx 0 cn.Yh*2*pi
        mn (val+z*ac/(4*pi)) ends
      else ends
  score.guardBy (cn.ok && U.valid && N.valid && z.valid && decide (L ≤ H))

abbrev Stats := Nat × Int

def merge (a d : Stats) : Stats := (a.1+d.1, min a.2 d.2)

/-- A failed test returns none. Both closed halves must pass before they can be combined. -/
def bisect (cn : Constants) (p : I) (test : Test) : Nat → Rat → Rat → Option Stats
  | 0, _, _ => none
  | fuel+1, l, h =>
    let score := payment cn test l h
    if !score.valid then none
    else if gt score p then some (1, score.millionths)
    else if h-l ≤ 1/1000000 then none
    else
      let mid := (l+h)/2
      match bisect cn p test fuel l mid, bisect cn p test fuel mid h with
      | some left, some right => some (merge left right)
      | _, _ => none

structure Job where
  test : Test
  l : Rat
  h : Rat
  deriving Repr

/-- Initial closed intervals include a graph transition point on both sides. -/
def jobs (n : Nat) : List Job :=
  [Mode.light, .two, .heavy, .split].flatMap fun mode =>
    let upper := min (if n < 18 then n-1-(if mode == .two then 1 else 0) else 20)
                     (if mode.low then 8 else 11)
    (List.range' 2 (upper-1)).flatMap fun (k : Nat) =>
      let l : Rat := if mode.low then 0 else 7
      let h : Rat := min (if mode.low then 7 else 11) k
      if l ≤ h then
        if mode == .heavy && (k == 9 || k == 10) then
          let mid := (k : Rat)-0.6
          [⟨⟨mode,k,0,false⟩,l,mid⟩, ⟨⟨mode,k,3,false⟩,mid,h⟩, ⟨⟨mode,k,0,true⟩,l,h⟩]
        else [⟨⟨mode,k,0,false⟩,l,h⟩]
      else []

def group (n last : Nat) : Option Stats := do
  let cn := constants n last
  let p := target n
  let stats ← (jobs n).mapM fun j => bisect cn p j.test 32 j.l j.h
  return stats.foldl merge (0, 10^12)

def groups : List (Nat × Nat) :=
  (List.range 14).map (fun i => (i+4,i+4)) ++
  [(18,19),(20,24),(25,29),(30,39),(40,59),(60,99),(100,199),(200,499),(500,999),(1000,0)]

def localRows : Option (List Stats) := groups.mapM fun (n,last) => group n last

def published : List Stats :=
  [(9,893),(21,76),(28,180),(40,220),(63,278),(101,3),(115,8),(144,38),
   (152,135),(186,3008),(156,3001),(144,3071),(138,3015),(159,6020),
   (190,8017),(173,8017),(146,8068),(142,8039),(136,8044),(128,8006),
   (125,8001),(127,8000),(120,8018),(121,8002)]

/-! ## Common neighbors and global enumeration in Section 12 -/

def common : Bool :=
  [((1,0.903) : Nat × I),(2,0.850),(3,0.874),(4,0.972)].all fun (i,cap) =>
    let d := (1+ofN i*0.065)^2-1
    let V := d+0.75
    let g := 2*(cosine (pi/ofN (i+5)))^2-1
    let E := d*d+mx (mx d (2*V*(1-g))) (V+0.75-2*g*root (0.75*V))
    gt cap E

def largeN : Bool := gt (1.2^3*0.008^3*250^2) (0.369^3)

abbrev GlobalStats := Nat × Int × Nat × Nat
/-- Test every j, including the cases excluded by (12.2), without an early exit. -/
def globalRows : Option GlobalStats := do
  let mut count := 0
  let mut best : Int × Nat × Nat := (10^12,0,0)
  for n in [13:250] do
    let p := target n
    for j in [1:n+1] do
      let w := cb (ofN j-0.368)
      if !w.valid then return ← none
      if !gt ((w+0.904)^3) (ofN n) then
        let z := w+0.045
        let L := ofN n-z^3-2.57*z^2-0.63
        if !gt L 0 then return ← none
        let pay := mn p (0.062/L)
        let y := 1.2*(cb (ofN j))^2
        let gain := if j ≥ 2 then b*ofN j*mx 0 (17.5-ofN n)/2 else 0
        let res := ofN (n-j)*pay+y*(p-pay)-0.369*ofN j/ofN n+gain
        if !gt res 0.0012 then return ← none
        count := count+1
        if res.millionths < best.1 then best := (res.millionths,n,j)
  return (count,best)

theorem local_count : (published.map Prod.fst).sum = 2864 := by decide

end Liu.Checks
