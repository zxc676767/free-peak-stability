import OPBudget
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}


def offsetCost (s u v : ℝ) (f : Space n → ℝ) :=
  V.coeff n s*offsetF s u v f^(n+1)/V.errorV s f

theorem budget_converges (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    Tendsto (fun f => (∫ y in Ioi (0:ℝ), bills s u v f y)+offsetCost s u v f) (near n s)
    (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [near_data n s,(isLittleO_iff.mp (budget hn hs h)) (half_pos hε)] with f hf he
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hf.2.le] at he
  rw [Real.dist_eq,offsetCost]
  have hu : (∫ y in Ioi (0:ℝ), bills s u v f y) = mismatch s u v f /V.errorV s f := by
    unfold bills mismatch JS.delta
    rw [integral_div]
  rw [hu,←add_div,div_sub_one hf.2.ne',abs_div,abs_of_pos hf.2,div_lt_iff₀ hf.2]
  exact he.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hf.2)

end Planar.OP
