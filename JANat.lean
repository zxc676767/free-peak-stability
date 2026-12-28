import JABase
import HRGamma

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


theorem law_succ (n : ℕ) : law ((n:ℝ)+1) = HR.gammaSucc n := by
  rw [law_eq (by positivity),HR.gammaSucc,HR.kernelLaw]
  simp [density,HD.w,Real.Gamma_nat_eq_factorial]

theorem law_one : law 1 = CX.noise := by
  rw [law_eq one_pos,CX.noise,Measure.restrict_congr_set Ioi_ae_eq_Ici]
  simp [density]

end Planar.JA
