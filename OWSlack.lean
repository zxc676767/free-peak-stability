import OPMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open OP
variable {n : ℕ} {r R a x h y z α c β ε d D : ℝ}

theorem extrapolate (hr : 0<r) (hx : r≤x) (hR : x≤R)
    (ha : 0<a) (hα : a≤α) (hh : 0<h)
    (hd : |h-x| ≤ a*r) (hz : z=x+(h-x)/α) :
    z^n ≤ x^n+(h^n-x^n)/α+
        R^n*penalty n/(a*r)^2*(h-x)^2 := by
  have hx' := hr.trans_le hx
  have ht := ha.trans_le hα
  have hs := mul_le_mul hα hx hr.le ht.le
  have hu : |(h-x)/(α*x)|≤1 := by
    rw [abs_div,abs_of_pos (mul_pos ht hx'),div_le_iff₀ (by positivity),one_mul]
    exact hd.trans hs
  have hp := mul_le_mul_of_nonneg_left (power_taylor hu n) (pow_nonneg hx'.le n)
  rw [← mul_pow,show x*(1+(h-x)/(α*x))=z by rw [hz];field_simp;ring] at hp
  have hv : -2≤(h-x)/x := (le_div_iff₀ hx').mpr (by linarith)
  have hl := mul_le_mul_of_nonneg_left (one_add_mul_le_pow hv n) (pow_nonneg hx'.le n)
  rw [← mul_pow,show x*(1+(h-x)/x)=h by field_simp] at hl
  have hk := penalty_nn n
  have hm := mul_le_mul_of_nonneg_right
    (div_le_div₀ (mul_nonneg (pow_nonneg (hx'.le.trans hR) n) hk)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx'.le hR n) hk)
      (by positivity : 0<(a*r)^2) (pow_le_pow_left₀ (by positivity) hs 2)) (sq_nonneg (h-x))
  rw [div_pow] at hp
  rw [show x^n*(1+(n:ℝ)*((h-x)/(α*x))+penalty n*((h-x)^2/(α*x)^2)) =
    x^n + (x^n*(1+(n:ℝ)*((h-x)/x))-x^n)/α+x^n*penalty n/(α*x)^2*(h-x)^2
    by field_simp;ring] at hp
  exact hp.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub hl le_rfl) ht.le)) hm)

theorem ray_bound (hn : 0<n) (hr : 0<r) (hx : r≤x) (hR : x≤R)
    (ha : 0<a) (hα : a≤α) (hh : 0<h) (hd : |h-x| ≤ a*r)
    (hz : z=x+(h-x)/α) (hb : r≤β*y) (hy : β*y≤z) (hs : z-β*y≤ε) :
    r^(n-1)*(z-β*y)^2 ≤
        ε*(x^n+(h^n-x^n)/α-β^n*y^n+R^n*penalty n/(a*r)^2*(h-x)^2) := by
  have ht := extrapolate (n:=n) hr hx hR ha hα hh hd hz
  have hp := power_lower hr hb hy hn
  rw [mul_pow] at hp
  have he := (sub_nonneg.mpr hy).trans hs
  have hk := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (pow_nonneg hr.le (n-1)) (sub_nonneg.mpr hy))
  linarith only [hk,mul_le_mul_of_nonneg_left ht he,mul_le_mul_of_nonneg_left hp he]
end Planar.OW
