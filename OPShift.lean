import OPWeight
import OPBudget
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}


def factorAt (n : ℕ) (s u v y : ℝ) :=
  4*Real.exp (-y)*(target n s*T s y)^n*|q u v y|

def varying (s u v y : ℝ) (f : Space n → ℝ) :=
  4*Real.exp (-y)*(secant s u v f y)^n*|q u v y|

theorem factor_pos (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (hy : y∈Ioo u v) :
    0<factorAt n s u v y := by
  have hq : q u v y≠0 := mul_ne_zero (sub_ne_zero.mpr hy.1.ne') (sub_ne_zero.mpr hy.2.ne)
  have ht := target_pos hs
  have hp := T_pos s (h.lo.trans hy.1)
  unfold factorAt
  positivity

theorem varying_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (y : ℝ) :
    Tendsto (varying s u v y) (near n s) (𝓝 (factorAt n s u v y)) := by
  have hl := (slope_limit hn hs h).mul ((offset_limit hn hs h).const_add (T s y))
  rw [add_zero] at hl
  exact ((hl.pow n).const_mul (4*Real.exp (-y))).mul_const |q u v y|

open LU

theorem bills_floor {f : Space (m+2) → ℝ} {e : Space (m+2) ≃L[ℝ] Space (m+2)}
    (h : Roots (m+2) s u v) (hf : Law s f) (hk : 0<slopeF s u v f)
    (hc : 0≤offsetF s u v f) (hv : 0<V.errorV s f) (hy : y∈Ioo u v)
    (he : MeasurePreserving e volume volume) (o w z : Space (m+2)) :
    varying s u v y f * ON.excess (move (normalized f v e o) (-w) z)
      (move (normalized f u e o) w z) (2*Real.sqrt (V.errorV s f))
      (alpha s u v (offsetF s u v f) y) ≤ bills s u v f y := by
  have hn : 0<m+2 := by omega
  have hu := alpha_volume h hf hk hc hy
  have hp := H_volume hf hn hk hc 0 (h.lo.trans hy.1)
  have hh := secant_cross (profile_arc hf hn) h.lo h.hi hk
  have hs : 0<secant s u v f y := hh.second.pos _ (h.lo.trans hy.1)
  have hb := mul_le_mul_of_nonneg_left hu (pow_nonneg hs.le (m+2))
  rw [hp] at hb
  rw [varying,ON.excess,secant_volume hn h hf hk hc he,mul_pow,Real.sq_sqrt hv.le,bills]
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (Real.exp_pos (-y)).le) (abs_nonneg (q u v y))
  have ha := mul_le_mul_of_nonneg_right
    (neg_le_abs (diff (m+2) (profile s f) (secant s u v f) y)) (abs_nonneg (q u v y))
  unfold diff at ha
  rw [diff,← mul_div_assoc,←div_div]
  apply div_le_div_of_nonneg_right _ hv.le
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2^2)]
  linarith only [ha,hd]

end Planar.OP
