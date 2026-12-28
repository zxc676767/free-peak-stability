import JSExcess

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem excess_comparison (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∀ᶠ f in near n s, 0≤excess s f ∧ mismatch s u v f ≤ 2*excess s f ∧
       excess s f ≤ 2*mismatch s u v f := by
  have hc : (excess s - mismatch s u v) =o[near n s] mismatch s u v := excess_equiv hn hs h
  filter_upwards [isLittleO_iff.mp hc (show (0:ℝ)<1/2 by norm_num)] with f hf
  have hd : 0≤mismatch s u v f := delta_nn _ _ _ _ _
  rw [Pi.sub_apply,Real.norm_eq_abs,Real.norm_of_nonneg hd,abs_le] at hf
  constructor
  · linarith
  constructor <;> linarith

/-- A sharper estimate in a two-constraint regime. In the square-root term
one only pays the excess over the optimal deficit at the prescribed mean. -/
theorem excess_upper (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hq : QuantitativeBM n) :
    ∃ C > 0, ∀ᶠ f in near n s, FP.dist s f ≤ C*(V.errorV s f+Real.sqrt (excess s f)) := by
  obtain ⟨u,v,h⟩ := roots_exist hn hs
  obtain ⟨D,hD,hD'⟩ := curvature_upper hn hs h hq
  refine ⟨D*Real.sqrt 2,by positivity,?_⟩
  filter_upwards [near_data n s,hD',excess_comparison hn hs h] with f hf hd he
  refine hd.trans ?_
  rw [mul_assoc,mul_add (Real.sqrt 2),← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left hf.2.le (Real.le_sqrt_of_sq_le (by norm_num)))
    (Real.sqrt_le_sqrt he.2.1)) hD.le

end Planar.JS
