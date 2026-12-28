import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A unit functional supports any convex residual set at its distance
from zero. No closure or primal attainment hypothesis is required. -/
theorem separator {S : Set F} (hc : Convex ℝ S) {d : ℝ}
    (hd : ∀ x ∈ S, d ≤ ‖x‖) :
    ∃ L : F →L[ℝ] ℝ, (∀ x, |L x| ≤ ‖x‖) ∧ ∀ x ∈ S, d ≤ L x := by
  by_cases h : d ≤ 0
  · exact ⟨0,fun x => by simp,fun x _ => by simpa using h⟩
  have hp := lt_of_not_ge h
  have hdis : Disjoint (Metric.ball (0:F) d) S := by
    exact disjoint_left.mpr fun x hx hx' => not_lt_of_ge (hd x hx')
      (by simpa [Metric.mem_ball] using hx)
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_open
    (convex_ball (0:F) d) Metric.isOpen_ball hc hdis
  have up : 0 < u := by simpa using hf 0 (Metric.mem_ball_self hp)
  let L : F →L[ℝ] ℝ := (d/u) • f
  have eq (x : F) : L x = (d/u) * f x := rfl
  have le (x : F) : L x ≤ ‖x‖ := by
    by_contra! hh
    have hx := (norm_nonneg x).trans_lt hh
    have hm : (d/L x) • x ∈ Metric.ball (0:F) d := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hp hx), div_mul_eq_mul_div, div_lt_iff₀ hx]
      exact mul_lt_mul_of_pos_left hh hp
    have hi := hf _ hm
    rw [map_smul,smul_eq_mul, div_mul_eq_mul_div,div_lt_iff₀ hx, eq, ← mul_assoc,
      mul_div_cancel₀ _ up.ne'] at hi
    exact lt_irrefl _ hi
  refine ⟨L,fun x => abs_le'.mpr ⟨le x, by simpa using le (-x)⟩,fun x hx => ?_⟩
  rw [eq,div_mul_eq_mul_div,le_div_iff₀ up]
  exact mul_le_mul_of_nonneg_left (hu x hx) hp.le

end Planar.JD

