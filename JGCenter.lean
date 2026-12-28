import JGIntegrable
import JGVariance

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

def mL (h : k ≤ n) := ∫ x, logP n k x ∂law h
def cL (h : k ≤ n) (x : Vec k) := logP n k x - mL h
def varL (h : k ≤ n) := ∫ x, cL h x ^ 2 ∂law h

theorem cL_two (hn : 0 < n) (h : k ≤ n) : Integrable (fun x => cL h x ^ 2) (law h) ∧
    varL h ≤ 4 / Real.exp 2 / JH.F n n := by
  letI := law_prob hn h
  have he : (fun x => cL h x ^ 2) =
      (fun x => logP n k x ^ 2 - (2*mL h)*logP n k x + mL h ^ 2) := by ext;unfold cL;ring
  have hi := log_power hn h (by decide : 0 < 2)
  have hj := (log_int hn h).const_mul (2*mL h)
  rw [varL,he]
  refine ⟨(hi.sub hj).add (integrable_const _),?_⟩
  erw [integral_add (hi.sub hj) (integrable_const _),integral_sub hi hj,
    integral_const_mul, integral_const,measureReal_univ_eq_one,one_smul]
  unfold mL
  linarith only [log_second hn h,sq_nonneg (∫ x, logP n k x ∂law h)]

theorem info_centered (hn : 0 < n) (h : k ≤ n) :
    ∀ᵐ x ∂law h, QP.centered (law h) (dens n k) x = cS h x - cL h x := by
  letI := law_prob hn h
  have hi : ∀ᵐ x ∂law h, info (dens n k) x =
    S k x - logP n k x + Real.log (JH.F n n) := info_formula hn h
  have he : entropy (law h) (dens n k) = meanS h - mL h + Real.log (JH.F n n) := by
    erw [entropy,integral_congr_ae hi,integral_add ((sum_int hn h).sub (log_int hn h)) (integrable_const _),
      integral_sub (sum_int hn h) (log_int hn h),integral_const,measureReal_univ_eq_one,one_smul]
    rfl
  filter_upwards [hi] with x hx
  rw [QP.centered,he,hx,cS,cL]
  ring

theorem log_var_bound (hn : 0 < n) (h : k ≤ n) {r : ℝ} (hr : 0 < r) :
    |var h - varS h| ≤ r⁻¹ * varS h + (r+1) * varL h := by
  have ia := cent_int hn h (show 0 < 2 by decide)
  have ib := (cS_two hn h).1
  have ic := (cL_two hn h).1
  have hi := (ib.const_mul r⁻¹).add (ic.const_mul (r+1))
  unfold var varS varL QP.variance
  rw [← integral_sub ia ib,← integral_const_mul,← integral_const_mul]
  erw [← integral_add (ib.const_mul r⁻¹) (ic.const_mul (r+1))]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae (ia.sub ib).abs hi ?_)
  filter_upwards [info_centered hn h] with x hx
  simp only [Pi.add_apply,Pi.sub_apply,hx]
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hr <;> field_simp <;>
    nlinarith only [sq_nonneg (cS h x + r*cL h x),sq_nonneg (cS h x-r*cL h x),
      mul_nonneg hr.le (sq_nonneg (cL h x))]

end Planar.JG
