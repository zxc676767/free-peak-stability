import LAPositive

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P : Set (Space 2)} {a b c p x y z t s u v : ℝ}

/-- One-sided positivity suffices for a nonpositive mixed term. -/
theorem one_side (ha : 0≤a) (hb : 0≤b) (hx : x<0)
    (h : ∀ t : ℝ, 0≤t → 0≤a+2*t*x+t^2*b) : x^2≤a*b := by
  rcases hb.eq_or_lt with h₀|h₀
  · have hp := h ((a+1)/(-(2*x))) (div_nonneg (by positivity) (by linarith))
    rw [← h₀,mul_zero,add_zero] at hp
    have he : 2*((a+1)/(-(2*x)))*x=-(a+1) := by
      have hq : -(2*x)≠0 := by linarith
      linear_combination -div_mul_cancel₀ (a+1) hq
    linarith only [hp,he]
  have hp := h (-x/b) (div_nonneg (by linarith) h₀.le)
  have he : a+2*(-x/b)*x+(-x/b)^2*b=(a*b-x^2)/b := by field_simp;ring
  rw [he] at hp
  linarith only [(le_div_iff₀ h₀).mp hp]

theorem lorentz (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hx : 0≤x) (hy : 0≤y)
    (hc' : 0≤c^2-a*b)
    (h₁ : c*y-b*x<0 → (c*y-b*x)^2≤(c^2-a*b)*(y^2-b*p))
    (h₂ : c*x-a*y<0 → (c*x-a*y)^2≤(c^2-a*b)*(x^2-a*p))
    (h₃ : x*y-p*c<0 → (x*y-p*c)^2≤(x^2-a*p)*(y^2-b*p)) :
    (c*y-b*x)^2≤(c^2-a*b)*(y^2-b*p) := by
  rcases lt_or_ge (c*y-b*x) 0 with h|h
  · exact h₁ h
  suffices hl : 0 ≤ 2*c*x*y-b*x^2-a*y^2-(c^2-a*b)*p by
    linarith only [mul_nonneg hb.le hl]
  rcases lt_or_ge (c*x-a*y) 0 with h'|h'
  · apply nonneg_of_mul_nonneg_right _ ha
    linarith only [h₂ h']
  rcases lt_or_ge (x*y-p*c) 0 with h''|h''
  · have hp : 0<p := pos_of_mul_pos_left (by linarith only [h'',mul_nonneg hx hy] : 0<p*c) hc.le
    apply nonneg_of_mul_nonneg_right _ hp
    linarith only [h₃ h'']
  apply nonneg_of_mul_nonneg_right _ hc
  linarith only [mul_nonneg h h',mul_nonneg hc' h'']

end Planar.LH
