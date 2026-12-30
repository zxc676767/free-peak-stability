import Z8DNegative
import Z8DNormal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8D
open TG QC
set_option maxHeartbeats 1600000
variable {p q a b r h u v C k m t y L : ℝ}


theorem stretch_mono (hk : 0 ≤ k) (ha : k ≤ a) : stretch k ≤ stretch a :=
  Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ hk ha 2))

theorem scale_mono (hk : 0 ≤ k) (ha : k ≤ a) :
    k / stretch k ≤ a / stretch a := by
  have h := hk.trans ha
  rw [div_le_div_iff₀ (stretch_pos _) (stretch_pos _)]
  apply le_of_sq_le_sq _ (mul_nonneg h (stretch_pos _).le)
  rw [mul_pow,mul_pow,stretch_sq,stretch_sq]
  linarith only [pow_le_pow_left₀ hk ha 2]

theorem cap_mono {x z : ℝ} (hx : x ≤ p) (hz : p ≤ z) :
    p^2+(1-p)^2 ≤ max (x^2+(1-x)^2) (z^2+(1-z)^2) := by
  rcases le_total p (1/2) with h|h
  · apply le_max_of_le_left
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ 1-p-x)]
  apply le_max_of_le_right
  nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (by linarith : 0 ≤ z+p-1)]

theorem box_bound {x₀ C₁ k₀ k₁ s₁ p₁ F₀ : ℝ}
    (hC : 0 ≤ C) (hp : p ≤ p₁) (hc : C ≤ C₁)
    (hk : 0 ≤ k) (hk₀ : k₀ ≤ k) (hk₁ : k ≤ k₁)
    (hs : 0 < s₁) (hs' : s₁ ≤ stretch k₁)
    (hx : x₀ ≤ k+y*stretch k) (hF : F₀ ≤ Phi x₀)
    (ht : p+C*k/stretch k ≤ 1)
    (h : min 1 (p₁+C₁*k₁/s₁) - F₀ < bound k₀) :
    p+C*k/stretch k - Phi (k+y*stretch k) < bound k := by
  have h1 : C*k/stretch k ≤ C₁*k₁/s₁ := by
    rw [mul_div_assoc,mul_div_assoc]
    have h2 := (scale_mono hk hk₁).trans (div_le_div_of_nonneg_left
      (hk.trans hk₁) hs hs')
    exact mul_le_mul hc h2 (div_nonneg hk (stretch_pos _).le) (hC.trans hc)
  have h2 := le_min ht (add_le_add hp h1)
  have h3 := hF.trans (QS.Phi_inc.monotone hx)
  unfold bound at *
  linarith only [h,h2,h3,hk₀]

theorem pos_argument {k₀ y₀ s₀ : ℝ} (hk : 0 ≤ k₀) (hk₀ : k₀ ≤ k)
    (hy : 0 ≤ y₀) (hy₀ : y₀ ≤ y) (hs : 0 ≤ s₀) (hs₀ : s₀ ≤ stretch k₀) :
    k₀+y₀*s₀ ≤ k+y*stretch k := add_le_add hk₀
  (mul_le_mul hy₀ (hs₀.trans (stretch_mono hk hk₀)) hs (hy.trans hy₀))

theorem neg_argument {k₀ k₁ u₁ s₁ : ℝ} (hk : 0 ≤ k)
    (hk₀ : k₀ ≤ k) (hk₁ : k ≤ k₁) (hs₁ : stretch k₁ ≤ s₁)
    (hu : 0 ≤ u) (hu₁ : u ≤ u₁) :
    k₀-u₁*s₁ ≤ k+(-u)*stretch k := by
  rw [neg_mul,←sub_eq_add_neg]
  exact sub_le_sub hk₀ (mul_le_mul hu₁ ((stretch_mono hk hk₁).trans hs₁)
    (stretch_pos _).le (hu.trans hu₁))

end Planar.Z8D