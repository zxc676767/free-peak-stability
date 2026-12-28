import HGInterpolation
import HGRatio

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

variable {f : Space n → ℝ} {k r w : ℝ}

/-- Uniform propagation of two-level symmetric-difference control in normalized
coordinates. Includes levels on either side of both calibration levels. -/
theorem normalized (hf : Law s f) (hc : 0 ≤ c) (hk : 0<k) (z : Space n)
    (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s) (ht : t ∈ BP.interval s)
    (hab : a<b) :
    let H := body s f k c z
    delta (H t) (H b) ≤ |volume.real (H t)-volume.real (H b)| +
      4*(ratio a b c t)^n * delta (H a) (H b) := by
  intro H
  have ha' : PR.Solid (H a) := body_solid hf hk hc z ha
  have hb' : PR.Solid (H b) := body_solid hf hk hc z hb
  have ht' : PR.Solid (H t) := body_solid hf hk hc z ht
  have hd := delta_nn (H a) (H b)
  have hh : 1 ≤ (ratio a b c t)^n := one_le_pow₀ (ratio_one ha.1 hab hc ht.1)
  have hh' := mul_le_mul_of_nonneg_right hh hd
  by_cases h₁ : t<a
  · obtain ⟨hu,hu',he⟩ := ratio_inner ha.1 hab hc ht.1 h₁
    apply (delta_inner ht'.compact hb'.compact ha'.compact hb'.nonempty hb'.convex
      hu hu' (inner_mix hf hc k z ha hb ht hab h₁)).trans
    apply add_le_add_left
    linarith only [hh',hd,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.mpr hu).le he n) hd]
  by_cases h₂ : b<t
  · obtain ⟨hu,hu',he⟩ := ratio_outer ha.1 hab hc ht.1 h₂
    apply (delta_outer ht'.compact hb'.compact ha'.compact ha'.nonempty ha'.convex
      hu hu' (outer_mix hf hc k z ha hb ht hab h₂)).trans
    apply add_le_add_left
    linarith only [hh',hd,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.mpr hu).le he n) hd]
  apply (delta_middle ht'.compact hb'.compact
    (middle_mix hf hc k z ha hb ht hab (le_of_not_gt h₁) (le_of_not_gt h₂))).trans
  apply add_le_add_left
  linarith only [hh',hd]

end Planar.HG
