import FHBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FH
variable {a b t x y : ℝ}

theorem log_lower (hx : 0 ≤ x) : 2*x/(2+x) ≤ Real.log (1+x) := by
  let F (y : ℝ) := (2+y)*Real.log (1+y) - 2*y
  have hd (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt F (Real.log (1+y)+(2+y)/(1+y)-2) y := by
    have hv : 1+y ≠ 0 := by positivity
    have hh := ((((hasDerivAt_id' y).const_add (2:ℝ)).mul
      (((hasDerivAt_id' y).const_add (1:ℝ)).log hv)).sub
      ((hasDerivAt_id' y).const_mul (2:ℝ)))
    convert hh using 1
    ring
  have hD : DifferentiableOn ℝ F (Ici 0) :=
    fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hD.continuousOn (hD.mono interior_subset)
    intro y hy
    have hy' := mem_Ici.mp (interior_subset hy)
    have hi := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+y)⁻¹)
    rw [Real.log_inv] at hi
    rw [(hd y hy').deriv,show (2+y)/(1+y)=1+(1+y)⁻¹ by field_simp; ring]
    linarith
  have hh := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [F,add_zero,Real.log_one,mul_zero,sub_self] at hh
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hh])

def P (a : ℝ) := 1+a+a^2/2+a^3/6+a^4/24

theorem poly_lower (ha : 0 ≤ a) : P a ≤ Real.exp a := by
  have h := Real.sum_le_exp_of_nonneg ha 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold P
  linarith only [h]

theorem exp_upper (ha : 0 < a) (hh : a^2 ≤ 2) :
    a-1+Real.exp (-a) < Real.log (1+a^2/2) := by
  have hp : 0 < P a := by unfold P;positivity
  have hu : a ≤ 3/2 := by nlinarith
  have hb : a^3 ≤ 3 := by
    nlinarith only [hu,mul_le_mul_of_nonneg_right hh ha.le]
  have ht : a^4 ≤ 4 := by
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) hh 2]
  have hf : 0 < 16-4*a^2-a^3-a^4 := by linarith
  have hg := mul_pos (pow_pos ha 3) hf
  refine lt_of_lt_of_le ?_ (log_lower (by positivity))
  rw [Real.exp_neg]
  have hi : (Real.exp a)⁻¹ ≤ (P a)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp (poly_lower ha.le)
  refine lt_of_le_of_lt (add_le_add_left hi (a-1)) ?_
  field_simp
  rw [div_lt_div_iff₀ hp (by positivity)]
  unfold P
  linarith only [hg]

end Planar.FH

