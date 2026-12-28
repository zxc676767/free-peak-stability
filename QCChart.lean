import QCResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QC
open Dimension ND NP NJ OP OQ BL HG OR
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ}

variable [Nontrivial (Space n)] {p : ℕ → ℕ} {B₀ : ℝ}

theorem Motion.chart_lower (h : Motion K S H d F)
    (hb : B₀ < best K F/(volRadius K)^n) :
    ∀ᶠ j in atTop, ∀ z w, B₀*d j < delta (PC.chart (S j) z) (PC.chart (H j) w) := by
  have ha : Tendsto (fun j => volRadius (S j)) atTop (𝓝 (volRadius K)) :=
    (h.first.mass h.body h.left).rpow_const (Or.inl h.body.pos.ne')
  have hi := h.optimum.div (ha.pow n) (pow_ne_zero _ (OR.vol_pos h.body).ne')
  filter_upwards [hi.eventually_const_lt hb] with j hj z w
  apply (lt_div_iff₀ (h.scale j)).mp
  refine hj.trans_le ?_
  have ht := div_pos (OR.vol_pos (h.left j)) (OR.vol_pos (h.right j))
  have hl := fit_le (S j) (H j) (z-(volRadius (S j)/volRadius (H j)) • w) (h.scale j) ht
  rw [PC.link_chart (h.left j) z w,mul_div_assoc] at hl
  exact (div_le_iff₀' (pow_pos (OR.vol_pos (h.left j)) n)).mpr hl
end Planar.QC
