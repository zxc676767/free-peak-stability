import TATelescope

/-! A common integrable third centered moment at unit rate. Rescaling
then gives all the summands of the Lyapunov numerator. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.TA
open Ref
variable {n j : ℕ} {s : ℝ}

theorem unit_third_integrable :
    Integrable (fun t : ℝ => |(-Real.log t) - 1| ^ 3) unitM := by
  have hi : Integrable (fun t : ℝ => t^(-(1/2):ℝ)) unitM := by
    by_contra h
    have hm := Ref.unit_moment (by norm_num : (-1:ℝ) < -(1/2))
    rw [Height.moment,integral_undef h] at hm
    norm_num at hm
  refine (hi.const_mul (48 * Real.exp (1/2))).mono'
    ((show Measurable (fun t : ℝ => |(-Real.log t) - 1| ^ 3) by fun_prop).aestronglyMeasurable) ?_
  have hh : ∀ᵐ t ∂unitM, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hh] with t ht
  have hlog := Real.log_nonpos ht.1.le ht.2.le
  have hp : 0 ≤ (-Real.log t+1)/2 := by linarith
  have he := Real.pow_div_factorial_le_exp _ hp 3
  norm_num [Nat.factorial] at he
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_def_of_pos ht.1,
    mul_assoc,← Real.exp_add]
  have hv : |(-Real.log t)-1| ≤ (-Real.log t+1) :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show (1:ℝ)/2+Real.log t * -(1/2) = (-Real.log t+1)/2 by ring]
  apply (pow_le_pow_left₀ (abs_nonneg _) hv 3).trans
  linarith only [he]

def third (j : ℕ) (s : ℝ) :=
  ∫ t, |U (1+(j:ℝ)*s) t - 1/(1+(j:ℝ)*s)|^3 ∂unitM

def thirdC := ∫ t, |(-Real.log t) - 1|^3 ∂unitM

theorem thirdC_nn : 0 ≤ thirdC := integral_nonneg fun _ => by positivity

theorem third_eq (hj : 0 < 1+(j:ℝ)*s) :
    Integrable (fun t => |U (1+(j:ℝ)*s) t - 1/(1+(j:ℝ)*s)|^3) unitM ∧
    third j s = thirdC / (1+(j:ℝ)*s)^3 := by
  simp only [third,thirdC,U,← sub_div,abs_div,abs_of_pos hj,div_pow,integral_div]
  exact ⟨unit_third_integrable.div_const _,trivial⟩

theorem third_le (hs : 0 < 1+(n:ℝ)*s) (hj : j ≤ n) :
    third j s ≤ (thirdC * Real.sqrt (largest n s)) * term j s := by
  have hp := smaller hs hj
  have hh : 1 / (1+(j:ℝ)*s) ≤ Real.sqrt (largest n s) := by
    have he := Real.sqrt_le_sqrt (term_le hs hj)
    rwa [term,Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq hp.le] at he
  rw [(third_eq hp).2]
  calc
    _ = (thirdC * (1 / (1+(j:ℝ)*s))) * term j s := by
      unfold term
      field_simp
      left
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh thirdC_nn) (term_pos hp).le

end Planar.TA
