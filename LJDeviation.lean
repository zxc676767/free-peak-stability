import LJAverage
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}
variable {S : Base n} {F G W H D : Space n → ℝ}
theorem fst_integrable (hF : Integrable F (μ S)) :
    Integrable (fun p : Space n × Space n => F p.1) (π₂ S) := by
  simpa using avg_integrable hF (left_mem_Icc.mpr zero_le_one)

theorem snd_integrable (hF : Integrable F (μ S)) :
    Integrable (fun p : Space n × Space n => F p.2) (π₂ S) := by
  simpa using avg_integrable hF (right_mem_Icc.mpr zero_le_one)

theorem pair_integrable (hF : Integrable F (μ S)) :
    Integrable (fun p : Space n × Space n => |F p.1 - F p.2|) (π₂ S) :=
  ((fst_integrable hF).sub (snd_integrable hF)).abs

theorem dev_integrable (hF : Integrable F (μ S)) :
    Integrable (fun x => |F x - ∫ y, F y ∂μ S|) (μ S) :=
  (hF.sub (integrable_const _)).abs

theorem abs_center_le (hF : Integrable F (μ S)) (c : ℝ) :
    |c - ∫ x, F x ∂μ S| ≤ ∫ x, |c - F x| ∂μ S := by
  have e : c - (∫ x, F x ∂μ S) = ∫ x, c - F x ∂μ S := by
    rw [integral_sub (integrable_const _) hF]
    simp
  rw [e]
  exact abs_integral_le_integral_abs

/-- Jensen's inequality against the second independent uniform variable. -/
theorem dev_le_pair (hF : Integrable F (μ S)) :
    (∫ x, |F x - ∫ y, F y ∂μ S| ∂μ S) ≤ ∫ p, |F p.1 - F p.2| ∂π₂ S := by
  rw [integral_prod _ (pair_integrable hF)]
  exact integral_mono (dev_integrable hF) (pair_integrable hF).integral_prod_left
    fun x => abs_center_le hF (F x)


end Planar.LJ
