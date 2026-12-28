"""Rational enclosures for the cut cube in Boundary.tex, Section 5."""
from fractions import Fraction as Q
from math import factorial

def exp_bound(x):
    assert 0 <= x <= 6
    terms = [x ** i / factorial(i) for i in range(49)]
    lo = sum(terms)
    next_term = terms[-1] * x / 49
    return lo, lo + next_term / (1 - x / 50)

def cdf(shape,x):
    # CDF of the gamma law of integer shape and unit rate.
    a,b = exp_bound(x)
    v = sum(x ** i / factorial(i) for i in range(shape))
    return 1-v/a,1-v/b

def price(n,x):
    # Includes the scaling 2/3 when the dimension drops.
    a,b = exp_bound(x)
    v = x ** n / (9 if n == 3 else 3)
    return v/b,v/a

# Both mean quantiles have their signed parameter in (-1/2,0).
# Every optimizer thus lies in [-1/2,1/2].
l,L = Q(1,1000), Q(1,4)
for n, left, right in [(3,Q(2),Q(6)), (2,Q(1),Q(5))]:
    a,b = cdf(n+1,Q(n))
    assert Q(1,4) < a <= b < Q(1,2)
    assert cdf(n+1,left)[1] < Q(1,4)
    assert cdf(n+1,right)[0] > Q(3,4)
    # Derivative of x^n exp(-x) has the sign of n-x.
    assert l < min(price(n,left)[0],price(n,right)[0])
    assert price(n,Q(n))[1] < L
eps = Q(1,16)
h = 4-eps**2/2
m = (3-eps)*eps**2
assert h*l > m*L

# A lower bound from the unmarked optimizer suffices. At that test the
# ordinary lower quantile is 3. The starred lower quantile is in (2,11/5).
a,b = cdf(4,Q(3))
assert cdf(3,Q(2))[1] < a <= b < cdf(3,Q(11,5))[0]
premium = price(2,Q(11,5))[0] - price(3,Q(3))[1]
assert premium > Q(7,250)
assert m*premium/2 > Q(1,6250)
print("BOUNDARY OK | n=3 s=0 | epsilon=1/16 | lower bound on excess cost per unit drop > 1/6250")

# Both negative masses are m/2 when the mark lies on a new facet.
# The mean balance 1/y + 2/(3t) = 2/3 gives t=2y/(2y-3).
# F4(y)-F3(t(y)) is strictly increasing on [5/2,3].
def star_position(y):
    return 2*y/(2*y-3)

def sign(y):
    a,b = cdf(4,y)
    c,d = cdf(3,star_position(y))
    if b<c: return -1
    assert a>d
    return 1

left,right = Q(5,2),Q(3)
assert sign(left)==-1 and sign(right)==1
for _ in range(56):
    y=(left+right)/2
    if sign(y)<0: left=y
    else: right=y

def marked(y):
    # Both prices are increasing in y throughout this bracket.
    return tuple(m*(a+b)/2 for a,b in zip(price(3,y),price(2,star_position(y))))

J0 = tuple(m*x for x in price(3,Q(3)))
Jp = marked(left)[0],marked(right)[1]
gap = Jp[0]-J0[1],Jp[1]-J0[0]
def enclose(label,pair):
    a,b=pair
    scale=10**15
    k=(a*scale).__floor__()
    assert Q(k,scale)<a<=b<Q(k+1,scale)
    print(f"{label} in (0.{k:015d}, 0.{k+1:015d})")
enclose("Unmarked cost / d",J0)
enclose("Marked cost / d",Jp)
enclose("Gap / d",gap)
