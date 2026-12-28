import HWGamma

noncomputable section
open Set Real
namespace Planar.Warp
variable {x y z c t : ℝ}
/-- The body is 0 ≤ z ≤ 1, 0 ≤ y ≤ 1 + b z, 0 ≤ x ≤ 1 + a z + k y.
Intercepts of the last two slanted planes in x,y coordinates are perturbed.
All constants here are exact rationals in ℝ. -/
def a : ℝ := 274/100
def b : ℝ := -4828/10000
def k : ℝ := 29/100
def P : ℝ := 1+b/2
def L : ℝ := 1+a/2
def Q : ℝ := L+k*P
def A0 : ℝ := 1+k/2
def A1 : ℝ := (1+b)*(1+a+k*(1+b)/2)
def V : ℝ := 1+(a+b)/2+a*b/3+k*(1+b+b^2/3)/2
def X : ℝ := 40745/100000
def Y : ℝ := -4297/10000
def Y0 : ℝ := (Q*Y-k*P*X)/L
def Z1 : ℝ := -(P*X+Q*Y)/A1
def Z0 : ℝ := (A1*Z1-a*P*X-b*Q*Y)/A0
def speed : ℝ := 2493/1000
def energy : ℝ := ((P*speed-Q)/(3*V))^2 - (k-2*speed)/(6*V)
def numerator : ℝ := (P*X*speed-Q*Y)/(6*V)

def vol (u v : ℝ) := u*v+(a*v+b*u)/2+a*b/3+k*(v^2+b*v+b^2/3)/2

theorem expansion (x y t : ℝ) :
    vol (1+x*t) (1+y*t) = V+(P*x+Q*y)*t+(2*x*y+k*y^2)*t^2/2 := by
  unfold vol V Q P L
  ring

theorem balance :
    P*X-P*X = 0 ∧ Q*Y-k*P*X-L*Y0 = 0 ∧
    A1*Z1-a*P*X-b*Q*Y-A0*Z0 = 0 ∧ P*X+Q*Y+A1*Z1 = 0 := by
  norm_num [Y0,Z0,Z1,A1,A0,P,Q,L,X,Y,a,b,k]

def BoxBounds (p q u : ℝ) :=
  -q ≤ X ∧ X ≤ p ∧ -q ≤ Y ∧ Y ≤ p ∧ -q ≤ Z1 ∧ Z1 ≤ p ∧
  -u ≤ Y0 ∧ Y0 ≤ p ∧ -u ≤ Z0 ∧ Z0 ≤ p

theorem box_bounds (hp : 40746/100000 < x) (hq : 42971/100000 < y)
    (hu : 50742/100000 < z) : BoxBounds x y z := by
  norm_num [BoxBounds,Y0,Z0,Z1,A1,A0,P,Q,L,X,Y,a,b,k]
  all_goals repeat' apply And.intro
  all_goals linarith

theorem strict_gain :
    0 < energy ∧ 261356/1000000 < numerator / Real.sqrt energy := by
  have h : 0 < energy := by norm_num [energy,V,speed,P,Q,L,a,b,k]
  refine ⟨h, (lt_div_iff₀ (Real.sqrt_pos.2 h)).2 ?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num [numerator,V,X,Y,speed,P,Q,L,a,b,k])
  rw [mul_pow,Real.sq_sqrt h.le]
  norm_num [numerator,energy,V,X,Y,speed,P,Q,L,a,b,k]
end Planar.Warp
