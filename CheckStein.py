"""Small rational checks for the high-variance estimate."""
from fractions import Fraction as F
from functools import lru_cache
def req(flag):
    if not flag:raise ValueError("rational certificate failed")
D=10**10
def low(x):return F((D*x).__floor__(),D)
def high(x):return -low(-x)
@lru_cache(None)
def eval_pt(x):
    t=se=si=F(1)
    for j in range(1,29):
        t*=-x*x/(2*j)
        se+=t
        si+=t/(2*j+1)
    a=F(39894,100000)
    b=F(39895,100000)
    P=low(F(1,2)+a*x*(si-t/57))
    Q=high(F(1,2)+b*x*si)
    g=low(a*(se-t))
    G=high(b*se)
    req(x>=0 and se-t>0 and Q<1)
    return P,Q,g,G
def mills(x):
    p,P,g,G=eval_pt(x)
    return (1-P)/G,(1-p)/g
for j in range(200):
    x=F(j,400)
    y=x+F(1,400)
    u=eval_pt(y)[1]
    upper=u*(1-x*mills(y)[0])+F(36,55)*y*eval_pt(x)[3]
    req(upper<F(53,100))
for j in range(200,680):
    x=F(j,400)
    y=x+F(1,400)
    p,P,g,G=eval_pt(x)
    _,V,h,_=eval_pt(y)
    upper=(1-p)*(V/h-F(1,2)/eval_pt(0)[3])/x
    req(upper < (F(9,20) if j<400 else F(38,100)))
req(mills(F(1,2))[1]<F(88,100))
req(mills(F(1))[1]<F(66,100))
for c,a,m in [(F(13,10),F(88,100),F(27,100)),(F(2),F(66,100),F(16,100))]:
    l,h=mills(c)
    req(1-c*l<m and c+(1-c*c)*h>a)
x=F(27,20)
req((1+x*x)*mills(x)[0]-x>F(1,5))
req(1-eval_pt(F(1,2))[1]>F(308,1000))
req(eval_pt(F(1))[0]>F(84,100) and 1-eval_pt(F(1))[1]>F(158,1000))
req(eval_pt(F(1))[3]<F(243,1000))
print("All normal kernel enclosures passed.")

# Check the elementary bounds used in the median and total-mass argument.
from math import factorial
def exp_upper(x):
    return sum(x**j/factorial(j) for j in range(21)) + x**21/factorial(21)/(1-x/22)
for n,g,k0,dmax in [(2,F(37,100),F(504,1000),F(293,1000)),
                     (3,F(38,100),F(521,1000),F(11,36))]:
    x=F(n)-F(1,3)
    req(x**(2*n) > g*g*factorial(n-1)**2*n*exp_upper(x)**2)
    req(4*g*g-dmax > k0*k0)
    for k in [k0,F(4,5)]:
        for d in [F(0),F(1,5),dmax]:
            cap=F(53,100)+(d/5 if d>F(1,5) else 0)
            req(max(d/k, k/2+d/(2*k), F(2,5)+d*F(5,8))<=cap)
req(F(707,1000)**2<F(1,2)<F(708,1000)**2)
req(F(53,100)+F(11,36)/5<F(592,1000))
req(F(708,1000)/5*(1-F(158,1000)/F(11,36))<=F(8,100))
req(F(36,55)*eval_pt(F(1))[3]<F(16,100))
print("Gamma, covariance-scale and mass endpoints passed.")
