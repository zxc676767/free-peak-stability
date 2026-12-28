import JAFubini
import JABetaDef

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


def pair (z : ℝ × ℝ) := (z.1/(z.1+z.2),z.1+z.2)
theorem pair_meas : Measurable pair := by unfold pair;fun_prop

theorem apply_pair {x t : ℝ} (hx : 0 < x) : pair (x*t,x-x*t) = (t,x) := by
  simp only [pair,add_sub_cancel,mul_div_cancel_left₀ _ hx.ne']

theorem prod_weight (ha : 0 < a) (hb : 0 < b) (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z ∂(law a).prod (law b)) =
      ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ),
       ENNReal.ofReal (density a x) * ENNReal.ofReal (density b y) * g (x,y) := by
  rw [lintegral_prod _ hg.aemeasurable,lin_law ha]
  apply lintegral_congr_ae
  filter_upwards with x
  have hm : Measurable (fun y => ENNReal.ofReal (density b y)*g (x,y)) :=
    (density_meas b).ennreal_ofReal.mul (hg.comp (measurable_const.prodMk measurable_id))
  rw [lin_law hb,← lintegral_const_mul _ hm]
  simp only [mul_assoc]

theorem jac_weight (ha : 0 < a) (hb : 0 < b) (g : ℝ × ℝ → ℝ≥0∞)
    (hx : 0 < x) (ht : t ∈ Ioo (0:ℝ) 1) :
    ENNReal.ofReal x * (ENNReal.ofReal (density a (x*t)) *
      ENNReal.ofReal (density b (x-x*t)) * g (pair (x*t,x-x*t))) =
      ENNReal.ofReal (density (a+b) x) * (ENNReal.ofReal (betaD a b t) * g (t,x)) := by
  rw [apply_pair hx,←mul_assoc _ _ (g _),←mul_assoc _ _ (g _),
    ←ENNReal.ofReal_mul (density_pos ha (mul_pos hx ht.1)).le,
    ←ENNReal.ofReal_mul hx.le,←ENNReal.ofReal_mul (density_pos (add_pos ha hb) hx).le,
    beta_scale ha hb hx ht]

end Planar.JA
