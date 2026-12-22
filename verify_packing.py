#!/usr/bin/env python3
"""Scalar checks for "Finite local balance, a linear Oler remainder and
the strong sausage conjecture in three dimensions".
Run python3 -I verify_packing.py. This checks neither the geometric
reductions nor the estimates used from the earlier preprint and Hales.
Python 3.10 or newer. Only the standard library is used.
"""
from math import isqrt, factorial
from fractions import Fraction as F
from functools import lru_cache

def require(ok,why):
    if not ok: raise ArithmeticError(why)

# Endpoints a,b represent [a/D,b/D]. Every operation encloses its
# real counterpart, including when a or b is negative.
D=10**22
class I:
    __slots__=('a','b')
    def __init__(self,a,b):
        self.a=a;self.b=b
        require(a<=b,'order')
    def __add__(x,y):
        y=iv(y);return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):return I(-x.b,-x.a)
    def __sub__(x,y):return x+-iv(y)
    def __rsub__(x,y):return iv(y)+-x
    def __mul__(x,y):
        y=iv(y);p=(x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b)
        return I(min(p)//D,-((-max(p))//D))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=iv(y)
        require(y.a>0,'positive denominator')
        return x*I(D*D//y.b,-((-D*D)//y.a))
    def __rtruediv__(x,y):return iv(y)/x
    def __pow__(x,n):
        require(type(n)==int and n>=0,'exponent')
        v=iv(1)
        for _ in range(n):v=v*x
        return v
    def sign(x):return 1 if x.a>0 else (-1 if x.b<0 else 0)

def iv(q):
    if isinstance(q,I):return q
    if type(q)==int:return I(D*q,D*q)
    require(isinstance(q,(str,F)),'no float inputs')
    z=F(q)*D;return I(z//1,-((-z)//1))
def root(x):
    x=iv(x);require(x.a>=0,'sqrt')
    return I(isqrt(x.a*D),isqrt(x.b*D)+1)
def atan(t):
    # Three half-angle reductions then the alternating series.
    for _ in range(3):t=t/(1+root(1+t*t))
    require(max(abs(t.a),abs(t.b))*5<=D,'atan range')
    v=iv(0);s=-(t*t)
    for j in range(15,-1,-1):v=v*s+iv(1)/(2*j+1)
    e=(D+5**33-1)//(5**33)
    return 8*(v*t+I(-e,e))

pi=4*atan(iv(1));rt2=root(2);rt3=root(3)
def gt(x,y,label):
    diff=iv(x)-y
    require(diff.a>0,label)
def hull(a,b):
    return I(iv(a).a,iv(b).b)
def acos(z): # argument nonnegative
    z=iv(z)
    return 2*atan(root((1-z)/(1+z)))
def cosine(t):
    gt(t,0,'cos input')
    gt(1,t,'cos Taylor')
    v=sum((-1)**i*t**(2*i)/factorial(2*i) for i in range(11))
    return v+I(-iv(F(1,factorial(22))).b,0)
def lower(x):return x.a*10**6//D
R=rt2/2
r0=1/root(pi*rt2)
o=3*acos(iv(1)/3)-pi
b=(6*o-pi)/(3*(4*pi-20*o))
A=1+12*b
c=iv('.521')
theta=34*pi/180
t=cosine(theta)
q=root(1-t*t)
def flux():
    # Thresholds, fluxes and global constants.
    u=rt3/pi
    gt(rt2*pi*u*u*(1+4*u/3),2,'planar threshold')
    gt(r0*r0,R*R-iv('1.10')**2/4,'long two-center sector')
    gt(A-pi*rt2*iv('.496')**2-2*b,0,'positive x')
    gt(iv('1.07418')-3*iv('.05514')-7*iv('.425')*iv('.26'),0,'large k slope')
    gt(b,'.03594','b')
    gt('.035942',b,'b upper')
    gt((2*pi/3-A)/(4*pi*R**2),'.1055','tau')
    gt(r0,'.4744249','radius lower')
    gt('.474425',r0,'radius upper')
    require((F('.6')**3*4-12*F('.1')**2*F('1.7'))/3==F('.22'),'cell volume')
    gt((6*iv('.22'))**2,iv('1.2')**3,'surface')
    gt(iv('.368'),1-4*r0/3,'delta')
    gt(4*pi*rt2/3,iv('1.809')**3,'BM')
    gt(iv('1.809')*(iv('.5')-r0),'.045','BM increment')
    gt(3*iv('1.809')*r0,'2.57','Steiner')
    gt(4*r0/3,'.63','ball')
    top=iv('.496')
    for i in range(800):
        r=r0+(top-r0)*hull(F(i,800),F(i+1,800))
        a=rt2*pi*r**2
        def field(x):
            return a*(x-4*r*x/(3*root(1-x*x)))-(A-a)*(1-x)+2*b
        gt(field(c),0,'c flux')
        gt(field(R),'.0200','R flux')
        gt('.023',field(R),'R high')
        tR=root(1-2*r*r)
        gt(tR,R,'cutoff')
        gt(iv('.76'),tR,'cutoff upper')
        gt(0,A-4*a*r/(3*root(1-R*R)**3)+iv('.34'),'slope')
        gt(0,field(tR)+(A-2*pi/3)*(iv('.76')-tR),'end')
        B=A-a
        lam=(1-c-2*b/B)/root(1-c*c)
        gt(lam,0,'lambda is positive')
        gt(pi/4,acos(c)-atan(lam),'component comparison')
        gt(acos(c)-atan(lam),iv('.670'),'tilt comparison')
        gt(0,R*field(R)-(1-R**2)*iv('.34'),'decreasing')
    gt(2*pi/3,A,'cap')
    gt(iv('1.10')*R,'.76','long arcs')
    def gam(l):
        l=iv(l)
        return pi*rt2*l*(2-l*l)/12 - A*(1-l*R)+2*b*(iv('1.26')-l)/iv('.26')
    gt('.004',gam(1)-iv('.0200'),'loss at one')
    gt(gam('1.10')-gam(1),'.01','concave chord')
    gt(r0*r0,iv(1)/6,'three centers')
    print('Flux and cell constants passed')
def lens(z):
    z=iv(z)
    h=acos(t/q*root((1-z)/(1+z)))
    x=(1+z)/2*(1-(t/q)**2*(1-z)/(1+z))
    return 4*(pi/2-acos(root(x))-t*h)
def geometry():
    # Directional graph. Here t=cos(theta) and q=sin(theta).
    u=1-1/(2*iv('1.26')**2)
    v=2*t*t-1
    gt(t*t,u,'crossings')
    gt((1+2*v)/3,u*u,'triangular face')
    for j in (u,v):
        for k in (u,v):
            gt(iv('.64'),(u-j*k)/root((1-j*j)*(1-k*k)),'degree')
    gt(acos(iv('.64')),pi/4,'azimuth')
    gt(2*pi*(1-t),'1.07418','area')
    gt('.05514',lens('.5'),'lens')
    gt(iv('.26')*iv('.425'),lens('.63')-lens('.5'),'secant')
    gt(iv('.425'),2*root(1-2*t*t/(1+u))/root(1-u*u)/4,'derivative')
    gt(iv('.25'),1/(2*iv('1.26')**3),'cos derivative')
    print('Separation, graph and lens constants passed')
def geometry_extra():
    gt(1-cosine(iv('.670'))**2,iv('.62')**2,'sin lower')
    gt((12*b-iv('.029'))*iv('.62')/4,'.062','cone payment')
    gt(R**2-r0**2,0,'projection')
    gt(iv('.55')**2,R**2-r0**2,'projection depth')
    gt(2*cosine(33*pi/180)**2-1,iv('.55')*R,'bridge')
    gt(acos(1-1/(2*iv('1.26')**2)),46*pi/180,'separation')
    gt(pi/3-iv('.24'),0,'angle')
    gt(iv('.24')*root(1-iv('.63')**2),iv('.13'),'pair derivative')
    gt(acos(1-1/(2*iv('1.26')**2)),pi/3-iv('.24'),'far pair')
    gt(1-R,iv('.25'),'field range')
    gt(iv('.486'),radius(8),'n >= 8')
    gt(2*pi/3-4*pi*rt2*iv('.486')**3/(3*R**3),iv('.13'),'headroom')
    gt((1-iv('.486')/rt3)/iv('1.065')**2,iv('.5'),'derivative 1')
    gt((1-iv('.486'))/(iv('1.065')**2*rt3/2),iv('.5'),'derivative 2')
    v=2*t*t-1
    gt(iv('.08')*t,'.065','graph latitude')
    gt(iv('4.22'),2*pi*(1-root(1-(5*theta/pi)**2)),'north face')
    u=iv('.578')
    for j in range(4):
        x,y,z=[u]*j+[v]*(3-j)
        E=2*atan(root(1-x*x-y*y-z*z+2*x*y*z)/(1+x+y+z))
        gt(E,iv('.44'),'triangle minimum')
def mx(*args):
    v=list(map(iv,args))
    return I(max(x.a for x in v),max(x.b for x in v))
def mn(*args):return -mx(*[-iv(x) for x in args])
@lru_cache(None)
def radius(n):
    if n==0:return r0
    L=F(47,100);H=F(50,100)
    def test(v):return rt2*pi*iv(v)**2*(n-1+4*iv(v)/3)-n
    for _ in range(43):
        M=(L+H)/2
        if test(M).sign()>0:H=M
        else:L=M
    gt(0,test(L),'radius lower')
    gt(test(H),0,'radius upper')
    return hull(L,H)

ac=2*pi*(1-R)
def target(n):
    if n<=12:return iv(0)
    if n<=16:return iv('.003')
    if n==17:return iv('.006')
    return iv('.008')
def constants(n,last):
    # last=0 denotes the limiting (smallest) radius. Capture a lower
    # bound for x, both extremes of y, upper e, lower P_0 and F_R.
    r=radius(n);s=radius(last)
    a=pi*rt2*r*r;e=a-1
    gt(iv('.496'),r,'radius ceiling')
    if n>=13:
        gt(iv('.369'),n*e,'error')
        gt(iv('.029'),e,'B0')
    def Y(r):return (2*A*(1-R)-4*b-pi*rt2*r**2*(1-2*r/3))/(4*pi)
    X=(A-a-2*b)/(4*pi*R)
    f=rt2*pi*s*s*(1-4*s/3)-A*(1-R)+2*b
    return X,Y(r),Y(s),e,4*pi*rt2*s**3/3,f
@lru_cache(None)
def caparea(k,m,gap):
    E=1 if k==2 else 3*k-6-gap
    return iv('1.07418')*k-iv('.05514')*E-iv('.425')*iv('.26')*min(k-1,7)*(k-m)
def enlarge(s,co,si):
    x=1-s/(2*pi)
    return 2*pi*(1-x*(co*t+si*q)+root(1-x*x)*(si*t-co*q))
@lru_cache(None)
def angles(k,m,gap):
    s=caparea(k,m,gap)
    gt(s,2*pi*(1-t),'at least one small cap')
    gt(4*pi-s,0,'area finite')
    gt(2*pi*(1+R*t+R*q),s,'no saturation for 45')
    U=4*pi-enlarge(s,R,R)
    N=4*pi-enlarge(mn(s,2*pi*(1+q)),iv(0),iv(1)) if (s-2*pi*(1+q)).a<0 else iv(0)
    return U,N
@lru_cache(None)
def depth(m):
    if m<=9:return iv(0)
    l=1+iv('.26')*iv(m-9)/3
    z=l/2*root(1-1/(3*l*l))-1/(rt3*l)*root(1-l*l/4)
    return mn(iv('.065'),mx(0,z))
@lru_cache(None)
def iso_terms(k,m,gap,split):
    # Small uncovered area. Return the upper endpoint for U and the coefficients
    # of P_0 and F_R in the value of B at that endpoint.
    s=caparea(k,m,gap)
    if split:
        h=2*pi*(1-t)
        gt(s,2*h,'two small caps')
        s=s-h
        U=4*pi-enlarge(s,R,R)-ac
    else:
        U=mn(ac,angles(k,m,gap)[0])
    U=mx(U,0)
    gt(5,U,'erosion range')
    x=1-U/(2*pi)
    y=root(mx(0,1-x*x))
    alpha=mn(R,R*(x-y));beta=R*(x+y)
    def G(z):
        return (1-alpha*z**3)/root(1-z*z)**3-3*beta/(2*(1-z*z))
    J=2*pi*(G(R)-G(mx(0,alpha)))
    return U,(U/R**3-J)/(4*pi),root(mx(0,2*U*(4*pi-U)))/(4*pi)
def payment(constants,k,L,H,gap,mode,interior):
    # L,H are weight endpoints. "interior" denotes the
    # min(T) > .065 case for k=9 or 10. Sites in D are handled globally.
    X,Yl,Yh,e,P,F0=constants
    U,N=angles(k,L,gap)
    base=b*(12-H)-e
    vals=[]
    z=iv('.13') if interior else 2*depth(L)
    if mode in ('light','heavy') and (U-ac).b>=0:
        val=X*(4*pi-U-ac)-b*(H-1)-mn(Yh,0)*(2*pi-N)-mx(0,Yh)*2*pi
        vals.append((val+z*ac/(4*pi),'chord'))
    if mode=='two':
        extra=4*pi-U-ac if k>2 else 2*R*(pi/3-iv('.24')*(2-L))
        vals.append((X*extra-b*(H-1)+mn(0,Yl)*50*pi/180,'two'))
    if mode in ['heavy','split','light']:
        vals.append((base,'U=0'))
        u,j,v=iso_terms(k,L,gap,mode=='split')
        vals.append((base+P*j+F0*v+(z-A)*u/(4*pi),'iso'))
    return min(vals,key=lambda a:a[0].a)
def limits(k,mode,interior):
    # Split at every change of graph bound. gap is the number of edges
    # subtracted from 3k-6 for k >= 3.
    lo0=F(0) if mode in ('light','two') else F(7)
    hi0=F(min(7 if mode in ('light','two') else 11,k))
    if lo0>hi0:return
    if k in (9,10) and mode=='heavy' and not interior:
        c0=k-F('.6')
        yield lo0,c0,0
        yield c0,hi0,3
    else:yield lo0,hi0,0

def local(n,last):
    cn=constants(n,last)
    P=target(n)
    count=0
    lowest=None
    for mode in ['light','two','heavy','split']:
        upper=min(n-1-(mode=='two') if n<18 else 20,8 if mode in ('light','two') else 11)
        for k in range(2,upper+1):
            for interior in ([False,True] if mode=='heavy' and k in (9,10) else [False]):
                todo=list(limits(k,mode,interior))
                while todo:
                    L,H,gap=todo.pop()
                    score,which=payment(cn,k,L,H,gap,mode,interior)
                    if (score-P).a<=0:
                        if H-L<=F(1,1000000):
                            raise ArithmeticError((n,last,mode,k,float(L),float(H),gap,interior,which,lower(score),lower(P)))
                        M=(L+H)/2
                        todo.extend([(L,M,gap),(M,H,gap)])
                    else:
                        count+=1
                        if lowest is None or score.a<lowest.a:lowest=score
    print('local',n,last,'leaves',count,'floor',lower(lowest),flush=True)

def common():
    # Four right endpoints. Use cos(2x)=2 cos(x)^2-1.
    for i,cap in enumerate(['.903','.850','.874','.972'],1):
        c=(1+i*iv('.065'))**2-1
        V=c+iv('.75')
        g=2*cosine(pi/(i+5))**2-1
        E=c*c+mx(c,2*V*(1-g),V+iv('.75')-2*g*root(iv('.75')*V))
        gt(iv(cap),E,'common '+str(i))
    print('Common neighbors: 5, 6, 7, 8. Mean at most 6.5.')
@lru_cache(None)
def cb(x):
    # Binary search by integer cubes in the scale of I.
    x=iv(x)
    def ic(u):
        l=0;h=1000*D
        require(0<=u<h**3,'cube range')
        while h-l>1:
            z=(l+h)//2
            if z**3<=u:l=z
            else:h=z
        return l
    return I(ic(x.a*D*D),ic(x.b*D*D)+1)
def global_check():
    # Stop at a j only when its exclusion is certified.
    # The exclusion increases monotonically with j.
    gt(iv('1.2')**3*iv('.008')**3*250**2,iv('.369')**3,'large n')
    rows=[]
    for n in range(13,250):
        p=target(n)
        for j in range(1,n+1):
            w=cb(F(j)-F('.368'))
            if ((w+iv('.904'))**3-n).a>0:break
            z=w+iv('.045')
            L=n-z**3-iv('2.57')*z**2-iv('.63')
            gt(L,0,'diameter')
            pay=mn(p,iv('.062')/L)
            Y=iv('1.2')*cb(j)**2
            res=(n-j)*pay+Y*(p-pay)-iv('.369')*j/n
            if j>=2:res+=b*j*mx(0,iv('17.5')-n)/2
            gt(res,'.0012',('global',n,j))
            rows.append((lower(res),n,j))
    print('global cases',len(rows),'minimum in millionths and n, j',min(rows))

# Rational checks for the linear remainder.
def check_angle_bounds():
    d = F("1.26")
    require(1-d*d/3 > F(2, 3)**2, "denominator in derivative of Z")
    require(-F(1, 3) < 1-F(2, 3)*d**2, "lower bound for derivative numerator")
    require(1-F(2, 3) == F(1, 3), "upper bound for derivative numerator")
    z2 = d**2-d**4/3
    u = 2*d**2-F(".997")
    require(0 < u and u**2 < 4*d**2*z2, "axial distance")
    require(3*3**2 > 9*F("1.56")**2, "cosine derivative with pi > 3")
    require(d**4/3+F(".26")**2/4 < 1, "large-u corner")
    require(2*F(2, 3)-F(1, 3) == 1, "contact equality")
    require(4*F(2, 3) > 2 and 2 > d**2, "two-layer separation")
    require(F(17,4)>F('.26')**2,'last factor of the angle bound')
    print("PASS  Height derivative, axial corner, angle slope and layer gap.")


def check_geometry_margins():
    delta = F(1, 1000)
    require((1+delta)**2/3 < F(1, 2), "wall circumradius")
    require((1+delta)**2 < 2, "acute wall and edge midpoint")
    require(1+2*delta < F("1.231"), "true edge outside critical range")
    require((F("1.3254")+2*delta)**2 < 2, "diagonal outside critical range")
    require((1+delta)**2 < F(2)**2, "chamber edge diameter bound")
    require(2 < (2-2*delta)**2, "chamber diagonal diameter bound")
    require(F(3, 4) > F(".85")**2, "planar separation margin")
    require(1+F("1.26") < 3, "allocation radius")
    require(3+2 == 5 and 25*3 < 9**2, "transport and hat constants")
    # Linear inequalities in a have positive slopes, so use a = 10.
    a = 10
    H = 10*a+20
    require(2*H+10+a+10 < 4*H-1, "matching buffer")
    require(4*H+2*(H+2) < 8*H, "reflected preimage buffer")
    # R_1 > 20H and L >= 100(R_1+H) give the following uniform bounds.
    require(3*16**2*4 < 100**2, "reference hat lower bound")
    require(F(7, 4)**2 > 3 and F(7, 4)+F(1, 100) < 3, "coarse grid support")
    print("PASS  Chamber, projection, support and matching margins.")


def check_reserves():
    require(F(".02")*F(".391") > F(".004"), "depth correction")
    require(F("1.02")+F(".10") == F("1.12"), "compensation bound")
    require(1-F(".96")*F("1.12")/2 > 0, "monotonicity in hat sum")
    threshold = F(".96")*(8*9)/(F(".96")-F(".95"))
    require(threshold == 6912, "truncation scale")
    require(F(".095")-F(".05")*F("1.02") == F(".044"), "depth reserve")
    require(1-F(".96") == F(".04") and F(".04")-F(".02") == F(".02"),
          "loss absorption")
    print("PASS  L >= 6912 for truncation, depth 0.044, final reserve 0.02.")


def check_tetrahedron():
    # Equality on four nodes proves a polynomial identity of degree <= 3.
    for m in range(4):
        count = F((m+3)*(m+2)*(m+1), 6)
        require(count == F(m**3, 6)+m**2+F(11*m, 6)+1, "tetrahedral count")
    print("PASS  Tetrahedral count by exact cubic interpolation.")


if __name__=='__main__':
    check_angle_bounds()
    check_geometry_margins()
    check_reserves()
    check_tetrahedron()
    flux()
    geometry()
    geometry_extra()
    for n in range(4,18):local(n,n)
    for a1,a2 in [(18,19),(20,24),(25,29),(30,39),(40,59),(60,99),
                  (100,199),(200,499),(500,999),(1000,0)]:
        local(a1,a2)
    common()
    global_check()
    print('PASS')

