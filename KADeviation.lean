import KAEstimate
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KA

variable {F G : ℝ → ℝ} {t : ℝ}

theorem fst_integrable (hF : Integrable F μ) :
    Integrable (fun p : ℝ × ℝ => F p.1) π₂ := by
  simpa using avg_integrable hF (left_mem_Icc.mpr zero_le_one)

theorem snd_integrable (hF : Integrable F μ) :
    Integrable (fun p : ℝ × ℝ => F p.2) π₂ := by
  simpa using avg_integrable hF (right_mem_Icc.mpr zero_le_one)

theorem pair_integrable (hF : Integrable F μ) :
    Integrable (fun p : ℝ × ℝ => |F p.1 - F p.2|) π₂ :=
  ((fst_integrable hF).sub (snd_integrable hF)).abs

theorem dev_integrable (hF : Integrable F μ) :
    Integrable (fun x => |F x - ∫ y, F y ∂μ|) μ :=
  (hF.sub (integrable_const _)).abs

theorem abs_center_le (hF : Integrable F μ) (c : ℝ) :
    |c - ∫ x, F x ∂μ| ≤ ∫ x, |c - F x| ∂μ := by
  have e : c - (∫ x, F x ∂μ) = ∫ x, c - F x ∂μ := by
    rw [integral_sub (integrable_const _) hF]
    simp
  rw [e]
  exact abs_integral_le_integral_abs

/-- Jensen's inequality against the second independent uniform variable. -/
theorem dev_le_pair (hF : Integrable F μ) :
    (∫ x, |F x - ∫ y, F y ∂μ| ∂μ) ≤ ∫ p, |F p.1 - F p.2| ∂π₂ := by
  rw [integral_prod _ (pair_integrable hF)]
  exact integral_mono (dev_integrable hF) (pair_integrable hF).integral_prod_left
    fun x => abs_center_le hF (F x)

/-- The reverse comparison holds at factor two, even when the
reference center is not the mean. -/
theorem pair_le_twice (hF : Integrable F μ) (c : ℝ) :
    (∫ p, |F p.1 - F p.2| ∂π₂) ≤ 2 * ∫ x, |F x-c| ∂μ := by
  have hi : Integrable (fun x => |F x-c|) μ := (hF.sub (integrable_const _)).abs
  refine (integral_mono (pair_integrable hF)
    ((fst_integrable hi).add (snd_integrable hi)) ?_).trans_eq ?_
  · intro p
    change |F p.1-F p.2| ≤ |F p.1-c|+|F p.2-c|
    rw [abs_sub_comm (F p.2) c]
    exact abs_sub_le _ _ _
  · simp only [Pi.add_apply]
    rw [integral_add (fst_integrable hi) (snd_integrable hi),avg_fst hi,avg_snd hi,two_mul]

end Planar.KA

