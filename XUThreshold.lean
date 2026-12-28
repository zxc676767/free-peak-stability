import XUReverse
import XUMotion

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {r s y z : ℝ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- Uniform two-sided bounds, before choosing any comparison density. -/
theorem thresholds (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    {S H : ℕ → Set (Space (m+2))}
    (h : QC.Motion Y S H (fun j => l j*separation s (l j) y z*d j) F)
    (hy : 0<y) (hyz : y<z) (hr : r<QC.best Y F*(1/T s y-1/T s z)) :
    ∀ᶠ j in atTop, let D := l j*separation s (l j) y z*d j
      let c := r*(l j*d j)
      c ≤ volume.real (S j) ∧ c ≤ volume.real (H j) ∧
        c ≤ QC.fit (S j) (H j) D*D ∧ c ≤ QC.fit (H j) (S j) D*D := by
  have h₁ := h.first.mass h.body h.left
  have h₂ := h.last.mass h.body h.right
  have h₃ := h.optimum.mul (sep_limit s hy hyz hl')
  have h₄ := (optimum_reverse h).mul (sep_limit s hy hyz hl')
  have hc := (hl'.mul hd').const_mul r
  rw [zero_mul,mul_zero] at hc
  filter_upwards [hc.eventually_lt h₁ h.body.pos,hc.eventually_lt h₂ h.body.pos,
    h₃.eventually_const_lt hr,h₄.eventually_const_lt hr] with j h₁j h₂j h₃j h₄j
  have he (a : ℝ) (ha : r<a*separation s (l j) y z) :
      r*(l j*d j)≤a*(l j*separation s (l j) y z*d j) := by
    rw [show a*(l j*separation s (l j) y z*d j)=a*separation s (l j) y z*(l j*d j) by ring]
    exact mul_le_mul_of_nonneg_right ha.le (mul_pos (hl j) (hd j)).le
  exact ⟨h₁j.le,h₂j.le,he _ h₃j,he _ h₄j⟩

end Planar.XU
