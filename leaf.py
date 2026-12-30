"""Rational witnesses for Planar.Z8J.Data. The Lean checker verifies every field."""
from fractions import Fraction as F
from CheckLift import L, cap, normalizer, pos_limit, neg_limit, Phi

def rat(x):
    x = F(x)
    if x.denominator == 1:
        return f"({x.numerator} : ℚ)"
    return f"({x.numerator}/{x.denominator} : ℚ)"

def leaf(box):
    (p, P), (k, K) = box[:2]
    e, a = 0, 1-p
    if not 0 < a <= 1:
        raise ValueError("left endpoint p must belong to [0,1)")
    while a < F(1, 2):
        a *= 2
        e += 1
    T, B, d = L(p), cap(p, P), normalizer(K)[0]
    if len(box) == 2:
        v, s = pos_limit(p), normalizer(k)[0]
        f = Phi(k+v*s)
    else:
        u, U = box[2]
        v, s = neg_limit(p), normalizer(K)[1]
        f = Phi(k-min(v, U)*s) if v >= u else F(0)
    return "⟨" + str(e) + ", " + ", ".join(map(rat, (T, B, d, v, s, f))) + "⟩"