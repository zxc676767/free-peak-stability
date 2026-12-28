import FSGComparison
import FSGLog

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FSG
open BP
variable {s l m a b c u v t y : ℝ}

theorem sharp_lt (hs : 0 < 1+s) (hl : 0 < l) (hc : (1+s)*l^2 ≤ 2) :
    Real.exp (G s l) - 1 < (1+s)*l^2/2 := by
  have hz := mul_pos (Real.sqrt_pos.mpr hs) hl
  have he : (Real.sqrt (1+s)*l)^2 = (1+s)*l^2 := by rw [mul_pow,Real.sq_sqrt hs.le]
  have hg := (G_le hs hl.le).trans_lt (logbound_strict hz (he.le.trans hc))
  rw [he] at hg
  have hexp := Real.exp_lt_exp.mpr hg
  rw [Real.exp_log (by positivity)] at hexp
  linarith only [hexp]

theorem sharp (hs : 0 < 1+s) (hl : 0 ≤ l) (hc : (1+s)*l^2 ≤ 2) :
    Real.exp (G s l) - 1 ≤ (1+s)*l^2/2 := by
  have hz := mul_nonneg (Real.sqrt_pos.mpr hs).le hl
  have he : (Real.sqrt (1+s)*l)^2 = (1+s)*l^2 := by rw [mul_pow,Real.sq_sqrt hs.le]
  have hg := (G_le hs hl).trans (logbound hz (he.le.trans hc))
  rw [he] at hg
  have hexp := Real.exp_le_exp.mpr hg
  rw [Real.exp_log (by positivity)] at hexp
  linarith only [hexp]

end Planar.FSG
