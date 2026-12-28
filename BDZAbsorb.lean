import BARResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDZ
variable {w L R I E : ℝ} {d a r e J : ℕ → ℝ}

/-- The term multiplying the area error is allowed to grow with the
unknown normalized volume gap. No preliminary energy bound is used. -/
theorem absorb (hw : 0<w) (hR : 0≤R)
    (hr : Tendsto r atTop (𝓝 R)) (he : Tendsto e atTop (𝓝 0))
    (ht : ∀ᶠ j in atTop, 0≤e j ∧ a j ≤ r j*d j + e j ∧
      w*(d j)^2 ≤ a j + e j*(1+a j)) (hL : R<L) :
    ∀ᶠ j in atTop, w*d j < L := by
  have h₁ : 0<L := hR.trans_lt hL
  have hc := (hr.add (he.mul hr)).add ((he.add (he.mul (he.const_add 1))).mul_const (w/L))
  simp only [zero_mul,add_zero] at hc
  filter_upwards [ht,hc.eventually_lt_const hL] with j hj hj'
  obtain ⟨he',ha,hq⟩ := hj
  by_contra! hb
  have hd : 0<d j := pos_of_mul_pos_right (h₁.trans_le hb) hw.le
  have hu : 1≤w/L*d j := by rw [div_mul_eq_mul_div]; exact (one_le_div h₁).mpr hb
  have hv := mul_le_mul_of_nonneg_left hu
    (show 0≤e j+e j*(1+e j) by positivity)
  have h₂ := mul_lt_mul_of_pos_right hj' hd
  have h₃ := mul_le_mul_of_nonneg_left ha he'
  linarith only [mul_le_mul_of_nonneg_right hb hd.le,hq,ha,h₂,h₃,hv]

end Planar.BDZ
