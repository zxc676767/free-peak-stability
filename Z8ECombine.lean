import Z8EMass
import QSPhi
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}


def factor (t : ℝ) : ℝ := if |t| ≤ 1/2 then 0.53 else if |t| ≤ 1 then 0.45 else 0.38

theorem factor_bound (t : ℝ) : factor t ≤ 0.53 := by
  unfold factor
  split_ifs <;> norm_num

/-- The correction is bounded by the positive mass. For the original
law, the stronger bound in the middle two intervals follows from
the lower bound for the integral of the regular second derivative.
For the reflected law it follows from the sign of the derivative. -/
structure Correction (d m t r : ℝ) : Prop where
  basic : r ≤ m
  refine : 1/5 < d → |t| ≤ 1 →
    r ≤ 0.8*m ∨ r ≤ m - 0.2*(if |t| ≤ 1/2 then 0.308 else 0.158)

theorem Correction.combine (h : Correction d m t r) (hm : m ≤ allowance d)
    (hd : 0 ≤ d) (hu : d ≤ 11/36) (hw : 0 < w) (hw' : w ≤ 0.708) :
    factor t*d + w*r ≤ 0.53*(d+w) := by
  have easy (e : r ≤ 0.53) : factor t*d + w*r ≤ 0.53*(d+w) := by
    linarith only [mul_le_mul_of_nonneg_right (factor_bound t) hd,
      mul_le_mul_of_nonneg_left e hw.le]
  unfold allowance at hm
  split_ifs at hm with hd'
  · exact easy (h.basic.trans hm)
  rcases le_or_gt |t| 1 with ht|ht
  · rcases h.refine (lt_of_not_ge hd') ht with h₁|h₁
    · exact easy (by linarith only [hm,hu,h₁])
    split_ifs at h₁ with he
    · exact easy (by linarith only [hm,hu,h₁])
    have h₂ : r ≤ 0.53 + (1/9)*d := by linarith only [hu,hm,h₁]
    rw [factor,if_neg he,if_pos ht]
    linarith only [mul_le_mul_of_nonneg_left h₂ hw.le,
      mul_le_mul_of_nonneg_right hw' hd,hd]
  rw [factor,if_neg (show ¬|t| ≤ 1/2 by linarith),if_neg ht.not_le]
  linarith only [mul_le_mul_of_nonneg_left (h.basic.trans hm) hw.le,
    mul_le_mul_of_nonneg_right hw' hd,hd]

/-- A signed discrepancy is at most a covariance term plus the scale
adjustment, plus a derivative correction multiplied by w. -/
def SteinBound (d w m t x : ℝ) : Prop :=
  ∃ r, Correction d m t r ∧ x ≤ factor t*d + w*r

theorem SteinBound.bound (h : SteinBound d w m t x) (hm : m ≤ allowance d)
    (hd : 0 ≤ d) (hu : d ≤ 11/36) (hw : 0 < w) (hw' : w ≤ 0.708) :
    x ≤ 0.53*(d+w) := by
  obtain ⟨_, h₁,h₂⟩ := h
  exact h₂.trans (h₁.combine hm hd hu hw hw')

open ND Dimension

/-- Formal reduction of the large-variance inequality. The inputs
are the integrated-quantile inequalities and the directed Stein
estimates at each real threshold. -/
theorem high {C G Z : ℝ → ℝ} {f : Space n → ℝ}
    (hf : Law 0 f) (hn : 2 ≤ n) (hw : w = 1/Real.sqrt n)
    (hb : b = BL.variance f / n) (hd : d = 1-b)
    (hu : 25/36 ≤ b) (hv : b ≤ 1) (hs : w < b)
    (s : Splits n d m C G Z)
    (upper : ∀ t, SteinBound d w m (t*Real.sqrt b) (QC.cdf f t-QC.Phi t))
    (lower : ∀ t, SteinBound d w m (-t*Real.sqrt b) (QC.Phi t-QC.cdf f t)) :
    QC.kol f ≤ 0.53 * (1/Real.sqrt n + (1-BL.variance f/n)) := by
  have hd' : 0 ≤ d := by linarith
  have hu' : d ≤ 11/36 := by linarith
  obtain ⟨hw₀,hw',h₂⟩ := dimension (d:=d) hn hw (by linarith)
  have hm := s.bound hd' hu' h₂
  rw [← hb,← hd,← hw,add_comm w]
  apply QC.kol_le hf
  intro t
  rw [abs_le]
  exact ⟨by linarith only [(lower t).bound hm hd' hu' hw₀ hw'],
    (upper t).bound hm hd' hu' hw₀ hw'⟩

end Planar.Z8E