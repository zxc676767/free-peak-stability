import Z8FPair
import JHHalf
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8F
open ND Dimension CX Z7
set_option maxHeartbeats 900000
variable {n : ℕ} {f : Space n → ℝ} {a b c u v t x y z w r : ℝ} {g : ℝ → ℝ}


def kappa (f : Space n → ℝ) := 1/Real.sqrt (BL.variance f)
def argument (f : Space n → ℝ) (t : ℝ) := (t-BL.mean f)/Real.sqrt (BL.variance f)

theorem stretch_eq (hv : 0 < BL.variance f) :
    Z8D.stretch (kappa f) = sd f * kappa f := by
  have hk : 0 < kappa f := by unfold kappa; positivity
  apply (sq_eq_sq₀ (Z8D.stretch_pos _).le (mul_pos (sd_pos f) hk).le).mp
  rw [Z8D.stretch_sq,mul_pow,sd,Real.sq_sqrt (by positivity),kappa,div_pow,
    Real.sq_sqrt hv.le]
  field_simp

theorem argument_eq (hv : 0 < BL.variance f) (t : ℝ) :
    argument f t = kappa f + center f t * Z8D.stretch (kappa f) := by
  rw [stretch_eq hv,center,←mul_assoc,div_mul_cancel₀ _ (sd_pos f).ne',argument,kappa]
  ring

theorem rho_eq (hv : 0 < BL.variance f) (t : ℝ) :
    rho f t = coeff f t * kappa f / Z8D.stretch (kappa f) := by
  have hk : 0 < kappa f := by unfold kappa; positivity
  rw [stretch_eq hv,coeff,mul_assoc,mul_div_cancel_right₀ _ (mul_pos (sd_pos f) hk).ne']

theorem original (hv : 0 < BL.variance f) (t : ℝ) :
    QC.cdf f (argument f t) = (sampling f).real {x | information f x ≤ t} := by
  simp only [QC.cdf,QC.standardized,argument,div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hv),
    sub_le_sub_iff_right]

theorem Check.upper (h : Check) (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hk : kappa f ≤ 5/6) (ht : 0 < t) :
    QC.cdf f (argument f t) - QC.Phi (argument f t) ≤ Z8D.bound (kappa f) := by
  letI := hf.sampling_prob
  have h₁ : kappa f ∈ Icc 0 (5/6) := ⟨by unfold kappa; positivity,hk⟩
  have h₂ := (original hv t).trans (unlift hf ht)
  rw [rho_eq hv] at h₂
  rw [h₂,argument_eq hv]
  exact h (forward hn hf ht) h₁ (h₂.symm.trans_le (QC.cdf_bounds hf _).2)

theorem Check.opposite (h : Check) (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (ht : 0 < t) :
    QC.Phi (argument f t) - left f t ≤ Z8D.bound (kappa f) := by
  have h₁ := reflected hn hf ht
  have hr : right f t ≤ 1 := by linarith only [h₁.hpq,h₁.hq]
  have h₂ := h h₁ (k:=0) (by norm_num) (by simpa using hr)
  simp only [mul_zero,zero_div,add_zero,zero_add,
    show Z8D.stretch 0 = 1 by norm_num [Z8D.stretch],mul_one,JH.Phi_neg] at h₂
  rw [argument_eq hv]
  exact Z8D.reverse (by unfold kappa; positivity) (by linarith only [h₂,h₁.hpq]) le_rfl

end Planar.Z8F