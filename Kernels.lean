import Shared
noncomputable section
namespace Planar

def F (q a : ℝ) := a^q * (1-q) * (1+q*(1-a))
def G (q a : ℝ) := a^(q+1) * q * (1-q) / 2

def F1 (q a : ℝ) := -(a^q * ((-Real.log a)*(1-q)*(1+q*(1-a)) + a + 2*q*(1-a)))
def F2 (q a : ℝ) := a^q * ((-Real.log a)^2*(1-q)*(1+q*(1-a))
    + 2*(-Real.log a)*(a+2*q*(1-a)) - 2*(1-a))

def G1 (q a : ℝ) := -(a^(q+1) * (q*(1-q)*(-Real.log a) - (1-2*q)) / 2)
def G2 (q a : ℝ) := -(a^(q+1) * (1+(1-2*q)*(-Real.log a) - q*(1-q)*(-Real.log a)^2/2))

end Planar
