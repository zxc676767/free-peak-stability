import OPTrace
import JSBudget
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}


def bills (s u v : ℝ) (f : Space n → ℝ) (y : ℝ) :=
  |diff n (profile s f) (secant s u v f) y| * |q u v y|/V.errorV s f

theorem bills_nn (hf : 0<V.errorV s f) (u v y : ℝ) :
    0≤bills s u v f y := div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hf.le

set_option maxHeartbeats 600000 in
theorem bills_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (ha : 1<a) :
    ∀ᶠ f in near n s, IntegrableOn (bills s u v f) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), bills s u v f y) +
        V.coeff n s*offsetF s u v f^(n+1)/V.errorV s f ≤ a := by
  filter_upwards [near_data n s,near_cross hn hs h,
    (isLittleO_iff.mp (budget hn hs h)) (sub_pos.mpr ha)] with f hf hc he
  refine ⟨(delta_int hs hc.2.2.first hc.2.2.second u v).div_const _,?_⟩
  unfold bills
  rw [integral_div,← add_div,div_le_iff₀ hf.2]
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hf.2.le] at he
  change mismatch s u v f + _ ≤ _
  linarith only [(abs_le.mp he).2]

theorem bills_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (ha : 1<a) :
    ∀ᶠ f in near n s, IntegrableOn (bills s u v f) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), bills s u v f y) ≤ a := by
  filter_upwards [near_data n s,near_cross hn hs h,bills_bound hn hs h ha] with f hf hc he
  exact ⟨he.1,(le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (V.coeff_pos hn hs).le (pow_nonneg hc.2.1 _)) hf.2.le)).trans he.2⟩

end Planar.OP
