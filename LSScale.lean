import LSChart
import LTAffine
noncomputable section
open MeasureTheory Set Filter Metric Module
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LS
open Dimension
variable {n : ℕ} {A B C : Set (Space n)} {x y z : Space n} {r : ℝ}


theorem radius_range (hn : 0<n) (hr : 0<r) (z : Space n) :
    ∃ a : ℝ, 0<a ∧ ∃ b : ℝ, 0<b ∧ ∀ C : Set (Space n), ∀ d : ℝ, 0<d →
      ball z r ⊆ C → C ⊆ closedBall 0 (n:ℝ) →
      1 ≤ d^n*volume.real C → d^n*volume.real C ≤ 2 → a≤d ∧ d≤b := by
  let p := volume.real (ball z r)
  let q := volume.real (closedBall (0 : Space n) (n:ℝ))
  have hp : 0<p := ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne
  have hq : 0<q := ENNReal.toReal_pos (measure_closedBall_pos volume 0
    (by exact_mod_cast hn : (0:ℝ)<n)).ne' measure_closedBall_lt_top.ne
  refine ⟨(1/q)^((n:ℝ)⁻¹),by positivity,(2/p)^((n:ℝ)⁻¹),by positivity,?_⟩
  intro C d hd h₁ h₂ h₃ h₄
  have he : 1/q ≤ d^n := (div_le_iff₀ hq).mpr (h₃.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono h₂ measure_closedBall_lt_top.ne) (by positivity)))
  have hf : d^n ≤ 2/p := (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left
    (measureReal_mono h₁ (measure_mono h₂ |>.trans_lt measure_closedBall_lt_top).ne)
    (by positivity : 0≤d^n)).trans h₄)
  have h5 := Real.rpow_le_rpow (by positivity) he (by positivity : 0≤(n:ℝ)⁻¹)
  have h6 := Real.rpow_le_rpow (by positivity) hf (by positivity : 0≤(n:ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast hd.le hn.ne'] at h5 h6
  exact ⟨h5,h6⟩

end Planar.LS
