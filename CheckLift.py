"""Rational interval certificate for the log-concave lift estimate. Python 3.11+."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
D=10**8
def floor(x):
    return F(x.__floor__())
def low(x):
    return floor(D*x)/D
def high(x):
    return -low(-x)
def sqlo(x):
    return F(isqrt(int(x*D*D)),D)
def squp(x):
    return sqlo(x)+F(1,D)
zero=F(0)
one=F(1)
rmax=F(5,6)
dmin=F(11,36)
const=F(53,100)
def req(flag):
    if not flag:raise ValueError("failed")
def atanh2(y):
    return 2*sum(y**(2*j+1)/(2*j+1) for j in range(8))
ln2=atanh2(F(1,3))
@lru_cache(None)
def L(p):
    # Lower bound on -log(1-p).
    q=1-p
    req(0<q<=1)
    m=0
    while q<F(1,2):
        q*=2
        m+=1
    return max(p,low(m*ln2+atanh2((1-q)/(1+q))))
@lru_cache(None)
def cdf(j):
    # Lower bound on Phi(j/4000). Integrated alternating Taylor series.
    x=F(j,4000)
    req(abs(x)<=4)
    term=total=x
    for i in range(1,35 if x<0 else 36):
        term*=(-x*x)/(2*i)
        total+=term/(2*i+1)
    c=F(39895 if total<0 else 39894,100000)
    return low(F(1,2)+total*c)
def Phi(x):
    return cdf(int(floor(4000*x)))
@lru_cache(None)
def neg_limit(p):
    if p==0:return F(3)
    q=1-p
    e=L(p)-p
    t=e/q
    best=zero
    for i in range(1,7):
        m=F(i,6)
        if t>=m:continue
        denom=t*t*q/p+2*m*t+m*m*(p+F(i-1,18))/q
        best=max(best,squp((m-t)**2/denom))
    return best
@lru_cache(None)
def pos_limit(p):
    v=L(p)
    if v<=1:return zero
    return sqlo(1/(1+2*(1-p)/p*(v/(v-1))**2))
@lru_cache(None)
def cap(p,P):
    return squp(max(p*p+(1-p)**2,P*P+(1-P)**2))
@lru_cache(None)
def normalizer(k):
    return sqlo(1+k*k),squp(1+k*k)
def upper(box):
    (p,P),(k,K)=box[:2]
    C=cap(p,P)
    if len(box)==3:
        u,U=box[2]
        vmax=neg_limit(p)
        if u>vmax:return -one
        if u>0:C=min(C,(1-p)*max(zero,1-L(p))/u)
        x=k-min(U,vmax)*normalizer(K)[1]
    else:
        x=k+pos_limit(p)*normalizer(k)[0]
    P0=min(one,P+C*K/normalizer(K)[0])
    return high(P0-Phi(x)-const*(dmin+rmax*k))
def check(box,depth=0):
    if depth>=54:raise ValueError((box,upper(box)))
    margin=upper(box)
    if margin<0:return (1,depth,margin)
    _,j=max(((b-a)/(5 if i==2 else 1),i) for i,(a,b) in enumerate(box))
    a,b=box[j]
    t=(a+b)/2
    A=check(box[:j]+[(a,t)]+box[j+1:],depth+1)
    B=check(box[:j]+[(t,b)]+box[j+1:],depth+1)
    return A[0]+B[0],max(A[1],B[1]),max(A[2],B[2])
if __name__=='__main__':
    print("nonnegative",check([(zero,one),(zero,rmax)]),flush=True)
    print("negative",check([(zero,F(16,25)),(zero,rmax),(zero,F(3))]),flush=True)

