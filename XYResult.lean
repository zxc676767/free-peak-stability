import XYW
import XYEvent

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XY
open Dimension ND Ref BP BL PR LB
variable {s y t c u v r : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob

theorem priceZ (hs : 0<1+2*s) (hq : LB.QData s U V) (hy : 0<y) :
    cZ s y ∈ Ioo (-1:ℝ) 1 ∧ U (cZ s y) = fZ s y ∧
      ∀ c∈Icc (-1:ℝ) 1, U c ≤ fZ s y + (1/hZ s y-1)*(c-cZ s y) := by
  letI := ν_prob hs
  have hc := cZ_in hs hy
  have hh : 0<hZ s y := mul_pos (by positivity) (T_pos s hy)
  obtain ⟨_,hu⟩ := hq.1
  have h₁ := tailZ_one hs hy
  have h₂ := tailZ_bias hs hy
  rw [← upper_z hs] at h₁ h₂
  exact ⟨hc,quantile_price hu (Z_meas s) (Z_atomless hs _) hh (Z_mass hs)
    h₁ h₂ hc rfl (by unfold fZ QZ RZ;ring)⟩

theorem priceW (hs : 0<1+2*s) (hq : LB.QData s U V) (hy : 0<y) :
    cW s y ∈ Ioo (-1:ℝ) 1 ∧ V (cW s y) = fW s y ∧
      ∀ c∈Icc (-1:ℝ) 1, V c ≤ fW s y + (1/hW s y-1)*(c-cW s y) := by
  letI := ν_prob hs
  have hc := cW_in hs hy
  have hh : 0<hW s y := mul_pos hs (T_pos s hy)
  obtain ⟨_,hv⟩ := hq.2
  exact ⟨hc,quantile_price hv (W_meas s) (W_atomless hs _) hh (W_mass hs)
    (tailW_one hs hy) (tailW_bias hs hy) hc rfl (by unfold fW QW RW;ring)⟩

end Planar.XY
