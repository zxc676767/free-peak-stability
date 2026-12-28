import HWExp

noncomputable section
namespace Planar.BBK

def A (y : ℝ) := 6 - Real.exp (-y)*(6+6*y+3*y^2+y^3)

def B (y : ℝ) := 6 - Real.exp (-y)*(6+6*y+3*y^2)

def p (y : ℝ) := Real.exp (-y)*y^3/9

def q (y : ℝ) := Real.exp (-y)*y^2/3

end Planar.BBK

