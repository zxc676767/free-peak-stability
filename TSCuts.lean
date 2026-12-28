import TSMoving
import TGInequality

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open TA TG
variable {u : ℕ → ℝ} {φ : ℕ → ℕ}

theorem Reg.cuts (h : Reg u) (hφ : Tendsto φ atTop atTop) {r : ℕ → ℝ}
    (hr : ∀ᶠ j in atTop, r j ∈ interval (u (φ j)))
    (hx : Tendsto (fun j => std (φ j) (u (φ j)) (r j)) atTop (𝓝 x)) :
    Tendsto (fun j => head (φ j) (u (φ j)) (r j)) atTop (𝓝 (TG.K⁻¹*TG.H x)) ∧
    Tendsto (fun j => cost (φ j) (u (φ j)) (r j) / tau (φ j) (u (φ j)))
      atTop (𝓝 (TG.K⁻¹*TG.G x)) := by
  constructor
  · apply ((h.height.comp hφ).mul (h.cdf hφ hx)).congr'
    filter_upwards [hr,hφ.eventually h.good] with j hj hg
    exact (head_eq hg.1 hg.2 hj).symm
  apply ((h.height.comp hφ).mul (h.centered_tail hφ hx)).congr'
  filter_upwards [hr,hφ.eventually h.good] with j hj hg
  exact (cost_eq hg.1 hg.2 hj).symm

theorem gaussian_max (he : C * (TG.K⁻¹*TG.G x) ≤ TG.K⁻¹*TG.H x * (1-TG.K⁻¹*TG.H x)) :
    C ≤ TG.K / 4 := by
  have hp := TG.K_pos
  have hq := TG.G_pos x
  have h := TG.inequality x
  field_simp at he
  rw [← div_div,div_le_div_iff_of_pos_right hp,le_div_iff₀ hp] at he
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  nlinarith only [he,h]

end Planar.TS
