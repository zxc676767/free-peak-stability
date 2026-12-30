import Z9RBase
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.Z9R
open ND Dimension
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c t : ℝ} {R : ℝ → ℝ}

namespace Profile
variable (h : Profile f R)
include h

theorem cont : ContinuousOn R (Ioi (0:ℝ)) := by
  simpa only [isOpen_Ioi.interior_eq] using h.concave.continuousOn_interior

theorem D_mono (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) : D R y ≤ D R x := by
  apply neg_le_neg
  apply h.concave.neg.monotoneOn_rightDeriv _ _ hxy
  · rwa [isOpen_Ioi.interior_eq,mem_Ioi]
  rwa [isOpen_Ioi.interior_eq,mem_Ioi]

theorem D_deriv (hx : 0 < x) : HasDerivWithinAt R (D R x) (Ioi x) x := by
  have hx' : x ∈ interior (Ioi (0:ℝ)) := by rwa [isOpen_Ioi.interior_eq,mem_Ioi]
  simpa only [Pi.neg_apply,neg_neg,D] using
    (h.concave.neg.hasDerivWithinAt_rightDeriv_of_mem_interior hx').neg

theorem tangent (hx : 0 < x) (hy : 0 < y) : R y-R x ≤ (y-x)*D R x := by
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · have h₁ := h.concave.slope_le_of_hasDerivWithinAt_Ioi hx hy hxy (h.D_deriv hx)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hxy)] at h₁
    rwa [mul_comm]
  · simp [hxy]
  have hx' : x ∈ interior (Ioi (0:ℝ)) := by rwa [isOpen_Ioi.interior_eq,mem_Ioi]
  have h₁ := (h.concave.neg.slope_le_leftDeriv_of_mem_interior hy hx' hxy).trans
    (h.concave.neg.leftDeriv_le_rightDeriv_of_mem_interior hx')
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hxy),Pi.neg_apply,Pi.neg_apply] at h₁
  unfold D
  linarith only [h₁]

theorem D_nn (hx : 0 < x) : 0 ≤ D R x := by
  by_contra! hd
  let y := x + R x / (-D R x)
  have hy : 0 < y := add_pos hx (div_pos (h.positive x hx) (neg_pos.mpr hd))
  have he : (y-x)*D R x = -R x := by
    unfold y
    rw [add_sub_cancel_left,div_neg_eq_neg_div,neg_mul,div_mul_cancel₀ _ hd.ne]
  linarith only [h.tangent hx hy,h.positive y hy,he]

theorem origin (hx : 0 < x) : x*D R x ≤ R x := by
  by_contra! ht
  have hd : 0 < D R x := pos_of_mul_pos_right ((h.positive x hx).trans ht) hx.le
  let y := (x*D R x-R x)/D R x
  have hy : 0 < y := div_pos (sub_pos.mpr ht) hd
  have he : y*D R x = x*D R x-R x := div_mul_cancel₀ _ hd.ne'
  linarith only [h.tangent hx hy,h.positive y hy,he]

theorem w_nn (x : ℝ) : 0 ≤ weight f R x := by
  unfold weight
  split
  · rename_i hx
    have h₁ := h.D_nn hx
    have h₂ := h.positive x hx
    unfold shape
    positivity
  split
  · exact measureReal_nonneg
  exact le_rfl

end Profile
end Planar.Z9R
