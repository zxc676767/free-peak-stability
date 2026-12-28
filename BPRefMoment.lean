import BPBase
import CXMoments
import RefVariance
import RefCDF

/-! The linear and constant profiles recover the limiting means. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

open Center

theorem ref_integrals (hs : 0 < 1+(n:ℝ)*s) (k : ℕ) :
    let p₀ := p (cube n) (W n s)
    normC n s * moment n (T s) k = (∫ y, p₀ y * y^k) := by
  let p₀ := p (cube n) (W n s)
  have e : (∫ y in Ici (0:ℝ), p₀ y * y^k) = ∫ y, p₀ y * y^k := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [show p₀ y = 0 from p_zero (Ref.W_nonneg hs) (lt_of_not_ge hy), zero_mul]
  change _ = (∫ y, p₀ y * y^k)
  rw [← e,integral_Ici_eq_integral_Ioi,moment,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only [p₀,p,tilt]
  rw [(tilted_exact hs).2 y hy]
  ring

theorem ref_int (hs : 0 < 1+(n:ℝ)*s) (hk : k ≤ 2) :
    IntegrableOn (fun y => Real.exp (-y)*(T s y)^n*y^k) (Ioi (0:ℝ)) := by
  let p₀ := p (cube n) (W n s)
  have hi : Integrable (fun y => p₀ y * y^k) := by
    interval_cases k
    · simpa only [pow_zero,mul_one] using p_int (cube n) (W_measurable n s)
    · simpa only [pow_one] using p_mom (W_measurable n s) (Ref.W_integrable hs)
    · exact p_second (W_measurable n s) (Ref.W_integrable hs) (Ref.W_second_integrable hs)
  have hc := (tilted_exact hs).1
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') _).mp
  refine hi.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  dsimp only [p₀,p,tilt]
  rw [(tilted_exact hs).2 y hy]
  ring

theorem ref_mass (hs : 0 < 1+(n:ℝ)*s) :
    normC n s * moment n (T s) 0 = 1 := by
  simpa using (ref_integrals hs 0).trans (by simpa using p_mass (cube n) (W_measurable n s))

theorem ref_avg (hs : 0 < 1+(n:ℝ)*s) :
    avg n (T s) = Center.mu n s := by
  have h : normC n s * moment n (T s) 1 = Center.mu n s + 1 := by
    rw [ref_integrals hs]
    simp only [pow_one,p_mean (W_measurable n s) (Ref.W_integrable hs),Ref.W_mean hs]
  have hc := (tilted_exact hs).1
  rw [avg,← mul_div_mul_left _ _ hc.ne',h,ref_mass hs,div_one,add_sub_cancel_right]

theorem unit_moment (n k : ℕ) : moment n (fun _ => 1) k = k.factorial := by
  have h := noise_nat k
  rw [noise_int,integral_Ici_eq_integral_Ioi] at h
  simpa [moment] using h

theorem unit_avg (n : ℕ) : avg n (fun _ => 1) = 0 := by
  norm_num [avg,unit_moment]

theorem unit_integrable (k : ℕ) :
    IntegrableOn (fun y => Real.exp (-y)*y^k) (Ioi (0:ℝ)) := by
  rw [← integrableOn_Ici_iff_integrableOn_Ioi,← noise_iff (fun y => y^k)]
  exact noise_int_nat k


end Planar.BP

