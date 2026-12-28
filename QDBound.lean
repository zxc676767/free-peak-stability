import QDTranslation
import VCRoot

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QD
open Dimension HG BL
variable {n : ℕ} {R r V d B : ℝ} {K : Set (Space n)} {z : Space n}

theorem dilation (hn : 0<n) (hk : PR.Solid K) (hr : 0<r) (z : Space n) :
    |r-1| * volume.real K ≤ delta K (shell K z r) := by
  have hh := volume_delta hk.compact (shell_compact hk z r)
  rw [shell_vol K z hr.le, abs_sub_comm, ←sub_one_mul,abs_mul,
    abs_of_nonneg measureReal_nonneg] at hh
  exact (mul_le_mul_of_nonneg_right (V.Cmp.abs_pow hn hr.le) measureReal_nonneg).trans hh

theorem bounds (hn : 0<n) (hk : PR.Solid K) (hz : 0∈K) (hv : 0<V)
    (h₀ : V≤volume.real K) (hR : 0<R) (ho : K ⊆ closedBall 0 R) (hr : 0<r)
    (hd : 0<d) (hb : delta K (shell K z r)/d ≤ B) (hsmall : B*d ≤ V/4) :
    |(r-1)/d|≤B/V ∧ ‖d⁻¹ • z‖ ≤ (8*R*B)/V := by
  have h := (div_le_iff₀ hd).mp hb
  have h₁ := correction hk hz z hr
  have he : delta K (shell K z 1) ≤ volume.real K/2 := by
    linarith only [h₁,h,hsmall,h₀]
  have h₂ := translation hk hR ho he
  have ha : |r-1| * V ≤ B*d :=
    (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)).trans ((dilation hn hk hr z).trans h)
  have hc : ‖z‖*V ≤ (8*R*B)*d := by
    refine (mul_le_mul_of_nonneg_left h₀ (norm_nonneg z)).trans (h₂.trans ?_)
    rw [show (8*R*B)*d=4*R*(2*(B*d)) by ring]
    exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h (by norm_num)))
      (by positivity)
  rw [abs_div,abs_of_pos hd,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),
    inv_mul_eq_div,div_le_div_iff₀ hd hv,div_le_div_iff₀ hd hv]
  exact ⟨ha,hc⟩

end Planar.QD
