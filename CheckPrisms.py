"""Rational enclosures for the three-dimensional example in Prisms.tex.
These are arithmetic checks supplementary to the general Lean theorem.
"""
from math import isqrt
from pathlib import Path
from runpy import run_path
from fractions import Fraction as Q

base = run_path(str(Path(__file__).with_name("CheckBoundary.py")))
m,eps=(base[k] for k in ("m","eps"))
left,right=(base[k] for k in ("left","right"))
assert eps == Q(1,16)
# Verify that the extreme price test is inside the certified interval.
assert Q(1,4) < base['cdf'](4,left)[0] <= base['cdf'](4,right)[1] < Q(3,4)
H,H0 = [tuple(2*q/m for q in base[k]) for k in ("Jp","J0")]
step=10**25
D=isqrt(384*step**2)
assert D**2<384*step**2<(D+1)**2
weight=(Q(3*step,64*(D+1)),Q(3*step,64*D))
eta=Q(1,2)
V=8-eps**3/3
rate=eps**2*(eta-eps)/(4*V)
def show(label,lo,hi):
    n=10**12
    j=(n*lo).__floor__()
    assert Q(j,n)<lo<=hi<Q(j+1,n)
    print(f"{label} in (0.{j:012d}, 0.{j+1:012d})")

show("Ordinary depth",1/right,1/left)
show("Contact depth",1-Q(3,2)/left,1-Q(3,2)/right)
show("Distance / d", rate*H[0],rate*H[1])
show("Distance / sqrt(b)",weight[0]*H[0],weight[1]*H[1])
show("Ordinary model / sqrt(b)",weight[0]*H0[0],weight[1]*H0[1])
show("Premium / sqrt(b)",weight[0]*(H[0]-H0[1]),weight[1]*(H[1]-H0[0]))
show("Relative increase",H[0]/H0[1]-1,H[1]/H0[0]-1)
