import JGTVGeometric

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

/-- Uniformly in the curvature parameter, the shifted peak factor costs
at most 4c on the indicated interval. -/
theorem offset_le (hc : 0 ≤ c) (h₁ : c≤1/4) (h₂ : -s*c ≤ 1/2) :
    Real.exp (BP.time (-s) c)-1 ≤ 4*c := by
  have hp : 0 < 1+s*c := by linarith only [h₂]
  have ht : BP.time (-s) c ≤ 2*c := by
    rcases lt_trichotomy s 0 with hs|hs|hs
    · rw [BP.time,if_neg (neg_pos.mpr hs).ne',div_le_iff₀ (neg_pos.mpr hs),neg_mul,sub_neg_eq_add]
      have he : 1-(1+s*c)⁻¹ = s*c/(1+s*c) := by field_simp
      have hu := Real.one_sub_inv_le_log_of_pos hp
      rw [he] at hu
      have hv : 2*(s*c) ≤ s*c/(1+s*c) := by
        rw [le_div_iff₀ hp]
        have ht : 1 ≤ 2*(1+s*c) := by linarith only [h₂]
        linarith only [mul_le_mul_of_nonpos_right ht (mul_nonpos_of_nonpos_of_nonneg hs.le hc)]
      linarith only [hv,hu]
    · rw [hs,neg_zero,BP.time,if_pos rfl]
      linarith only [hc]
    rw [BP.time,if_neg (neg_ne_zero.mpr hs.ne'),neg_mul,sub_neg_eq_add,neg_div_neg_eq,
      div_le_iff₀ hs]
    linarith only [Real.log_le_sub_one_of_pos hp,mul_nonneg hs.le hc]
  let t := BP.time (-s) c
  have he : (1-t)*Real.exp t ≤ 1 := by
    have h := Real.add_one_le_exp (-t)
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
    linarith only [h]
  have hb : t ≤ 2*c := ht
  have hp' := Real.exp_pos t
  have hle : Real.exp t ≤ 2 := by
    linarith only [he,mul_le_mul_of_nonneg_right (show t≤1/2 by linarith only [hb,h₁]) hp'.le]
  change Real.exp t-1 ≤ 4*c
  linarith only [he,mul_le_mul_of_nonneg_right hb hp'.le,mul_le_mul_of_nonneg_left hle hc]

theorem overflow_le (hf : Law s f) (hk : 0<k) (hc : 0≤c) (h₁ : c≤1/4)
    (h₂ : -s*c ≤ 1/2) (W : Set (Space n)) :
    overflow f s k c W ≤ 4*(M f*k^n)*volume.real W*c^(n+1) := by
  unfold overflow
  have hp := hf.M_eq.1
  have hv : 0 ≤ volume.real W := measureReal_nonneg
  refine (mul_le_mul_of_nonneg_left (offset_le hc h₁ h₂) (by positivity :
    0 ≤ M f*(k*c)^n*volume.real W)).trans_eq ?_
  rw [mul_pow,pow_succ]
  ring

end Planar.JGTV
