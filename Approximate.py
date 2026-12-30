"""Illustrative decimals only. See Z8BOptimum for the rigorous enclosure."""
from decimal import Decimal as D,localcontext
from math import factorial
with localcontext() as ctx:
    ctx.prec=80
    K=(2*D("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899")).sqrt()
    lo,hi=D("0.02"),D("0.05")
    for j in range(180):
        a=(lo+hi)/2
        p=(-a).exp()
        m=a-1+p
        V=1-2*a*p-p*p
        z=m/V.sqrt()
        L=(a.exp()+p-2-a*a)*(-z*z/2).exp()/(V*V.sqrt())
        if L>K:lo=a
        else:hi=a
    S=p-D("0.5")+sum(z*(-z*z/2)**j/(factorial(j)*(2*j+1)) for j in range(24))/K
    for name,val in [('a',a),('C',S),('atom',p),('lower edge',-z),('upper edge',(a-m)/V.sqrt())]:
        print(f"{name} ~ {val:.19f}")
