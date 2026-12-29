import Z7NLat
import Z7DWeights
import Z7NEnd
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7N
variable {n : ℕ} {a b x y z t : ℝ}

open Z7P
variable {c D : ℝ}

def sigma (c : ℝ) := ∫ e, (core c e)^2 ∂CX.noise

theorem var_ratio (h : Z7P.Good c D) :
    Tendsto (fun m => varL c (rad D m)/(rad D m)^2) atTop (𝓝 (sigma c)) := by
  simp only [varL,sigma,←integral_div,←div_pow]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1) _ _ (integrable_const _)
  · filter_upwards [CX.noise_nonneg] with e he
    simp_rw [sub_div]
    exact ((log_limit h.hc.2 h.D_pos he).sub (mean_limit h.hc.2 h.D_pos)).pow 2
  · exact Eventually.of_forall fun m =>
      ((((L_meas c (rad D m)).sub measurable_const).div_const _).pow_const _).aestronglyMeasurable
  filter_upwards [eventually_gt_atTop 0] with m hm
  filter_upwards [CX.noise_nonneg] with e he
  have hd := h.rad_pos hm
  simp only [Real.norm_eq_abs, abs_pow, abs_div, abs_of_pos hd]
  exact pow_le_one₀ (by positivity)
    ((div_le_one hd).mpr (centered_bound h.hc.2 hd.le he))

theorem cov_zero (h : Z7P.Good c D) :
    Tendsto (fun m => covL c (rad D m)) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht := (rad_zero h.D_pos).const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact covL_bounds h.hc.2 (h.rad_pos hm).le

def shape (c D : ℝ) (m : ℕ) := Z7P.budget (wt c (gam c) (rad D m) m) m
def residual (c D : ℝ) := c^2 - (gam c/D)^2*sigma c

theorem budget_limit (h : Z7P.Good c D) :
    Tendsto (fun m => shape c D m / m) atTop (𝓝 (residual c D)) := by
  have ht := (((cov_zero h).const_mul (2*c*gam c)).const_sub (c^2)).sub
    ((var_ratio h).const_mul ((gam c/D)^2))
  rw [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  dsimp only [shape]
  rw [budget_eq c _ _ le_rfl]
  have hd := h.D_pos
  rw [show (rad D m)^2=1/(D^2*m) by
    rw [rad,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),one_pow]]
  field_simp
  ring

theorem residual_pos (h : Z7P.Good c D) : 0 < residual c D := by
  apply (half_pos (sq_pos_of_pos h.hc.1)).trans_le
  refine ge_of_tendsto (budget_limit h) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (h.budget_bound hm).1

theorem shape_top (h : Z7P.Good c D) : Tendsto (fun j => shape c D (msize j)) atTop atTop := by
  have ht := (budget_limit h).pos_mul_atTop (residual_pos h)
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ha : Tendsto (shape c D) atTop atTop := by
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)
  exact ha.comp msize_top

theorem shape_scale (h : Z7P.Good c D) :
    Tendsto (fun j => Real.sqrt (shape c D (msize j))/stdScale (c^2) j) atTop
      (𝓝 (Real.sqrt (residual c D)*(1/Real.sqrt (c^2)))) := by
  have ht := ((budget_limit h).sqrt.comp msize_top).mul (size_scale (sq_pos_of_pos h.hc.1))
  apply ht.congr'
  filter_upwards with j
  have hp : 0 < (msize j:ℝ) := by exact_mod_cast msize_pos j
  have hs : 0 ≤ shape c D (msize j) := Finset.sum_nonneg (s:=Finset.range (msize j)) fun i _ => (h.wt_pos (msize_pos j) i).le
  simp only [Function.comp_apply,Real.sqrt_div hs]
  field_simp

end Planar.Z7N
