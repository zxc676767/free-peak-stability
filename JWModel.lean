import JWPrices
import JWBalance

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
structure Fit where
  peak : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  slopeX : ℝ
  slopeY : ℝ
  slopeZ : ℝ
  lowerX : ℝ → ℝ
  lowerY : ℝ → ℝ
  lowerZ : ℝ → ℝ
  admissibleX : Ray lowerX
  admissibleY : Ray lowerY
  admissibleZ : Ray lowerZ

namespace Fit
variable (B : Fit)

def cost (t : ℝ) := total
  (fee (dx t B.peak B.x B.y B.z) B.slopeX)
  (fee (dy t B.peak B.y B.z) B.slopeY)
  (fee (dz t B.peak B.z) B.slopeZ)
  (radialFee B.x B.lowerX) (radialFee B.y B.lowerY) (radialFee B.z B.lowerZ)

def signedMass (t : ℝ) := total
  (dx t B.peak B.x B.y B.z-3*B.slopeX)
  (dy t B.peak B.y B.z-3*B.slopeY)
  (dz t B.peak B.z-3*B.slopeZ)
  (B.x-3*radialMean B.lowerX) (B.y-3*radialMean B.lowerY) (B.z-3*radialMean B.lowerZ)

theorem dual_lower (t : ℝ) :
    6*Warp.V*numerator*t ≤ B.cost t - bias*B.signedMass t := by
  rw [← prices_cancel t B.peak B.x B.y B.z]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := face_prices
  refine (total_mono (h1 _ B.slopeX) (h2 _ B.slopeY) (h3 _ B.slopeZ)
    (h4 _ _ B.admissibleX) (h5 _ _ B.admissibleY) (h6 _ _ B.admissibleZ)).trans_eq ?_
  unfold cost signedMass total excess
  ring

theorem normalized_lower (h : B.signedMass 1 = 0) :
    261356/1000000 < B.cost 1/(6*Warp.V*Real.sqrt energy) := by
  have hv := constants.1
  have hq := Real.sqrt_pos.mpr strict_gain.1
  have he := B.dual_lower 1
  rw [h,mul_zero,sub_zero,mul_one] at he
  refine strict_gain.2.trans_le ?_
  rw [div_le_div_iff₀ hq (by positivity)]
  convert mul_le_mul_of_nonneg_right he hq.le using 1
  ring

end Fit
end Planar.JW
