import YKStrong
import YRMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YU
open Dimension ND NP NJ OP BL HG YR

variable {n : ℕ} {A B : ℕ → Set (Space n)} {D : ℕ → ℝ} {F : Dir n → ℝ}

theorem pair_limit (hn : 0<n) (hd : ∀ j, 0<D j)
    (ha : ∀ᶠ j in atTop, PR.Solid (A j) ∧ 0 ∈ interior (A j))
    (hb : ∀ᶠ j in atTop, PR.Solid (B j) ∧ 0 ∈ interior (B j))
    (h : Strong (fun j ω => (power (A j) ω-power (B j) ω)/((n:ℝ)*D j)) F) :
    Tendsto (fun j => delta (A j) (B j)/D j) atTop (𝓝 (∫ ω, |F ω| ∂σ n)) ∧
    Tendsto (fun j => (volume.real (A j)-volume.real (B j))/D j)
      atTop (𝓝 (∫ ω, F ω ∂σ n)) := by
  constructor
  · refine (YK.strong_abs h).integral.congr' ?_
    filter_upwards [ha,hb] with j hj hj'
    have hp : 0<(n:ℝ)*D j := mul_pos (by positivity) (hd j)
    simp only [abs_div,abs_of_pos hp]
    rw [QC.gap hn hj.1 hj.2 hj'.1 hj'.2,integral_div,div_div]
  · refine h.integral.congr' ?_
    filter_upwards [ha,hb] with j hj hj'
    obtain ⟨hi,hv⟩ := power_mass hn hj.1 hj.2
    obtain ⟨hi',hv'⟩ := power_mass hn hj'.1 hj'.2
    rw [integral_div,integral_sub hi hi',hv,hv',←sub_mul,mul_comm (n:ℝ),
      mul_div_mul_right _ _ (by positivity : (n:ℝ)≠0)]

end Planar.YU
