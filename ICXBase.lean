import ICWClosed
import Mathlib.MeasureTheory.Function.ContinuousMapDense
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICX
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p : Space n}
  {F G : Dir n → ℝ} {D : Dual n → ℝ} {ε : ℝ}

/-- Scalar functions which have a measurable representative on the dual space. -/
def Factored (K : Set (Space n)) (F : Dir n → ℝ) :=
  ∃ f : Dual n → ℝ, Measurable f ∧ ∀ᵐ ω ∂σ n, F ω = f (nu K 0 ω)

theorem approx (hi : Integrable F (σ n)) (hf : Factored K F) (he : 0<ε) :
    ∃ D : Dual n → ℝ, Continuous D ∧ Integrable (fun ω => D (nu K 0 ω)) (σ n) ∧
      (∫ ω, |F ω - D (nu K 0 ω)| ∂σ n) < ε := by
  obtain ⟨f,hm,ha⟩ := hf
  have hn := nu_meas K 0
  have ht : Integrable f ((σ n).map (nu K 0)) :=
    (integrable_map_measure hm.aestronglyMeasurable hn).mpr (hi.congr ha)
  obtain ⟨g,hg,hg'⟩ := ht.exists_boundedContinuous_integral_sub_le (half_pos he)
  refine ⟨g,g.continuous,hg'.comp_aemeasurable hn,lt_of_le_of_lt ?_ (half_lt_self he)⟩
  rw [integral_map (f:=fun x => ‖f x-g x‖) hn ((ht.sub hg').norm.aestronglyMeasurable)] at hg
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hg
  filter_upwards [ha] with ω hω
  simp only [Pi.sub_apply,Real.norm_eq_abs,hω]

/-- Continuous nonpositive approximation, with the sign enforced on the
entire dual space, including normals outside the pushforward support. -/
theorem approx_nonpos (hi : Integrable F (σ n)) (hf : Factored K F)
    (hs : ∀ᵐ ω ∂σ n, F ω ≤ 0) (he : 0<ε) :
    ∃ D : Dual n → ℝ, Continuous D ∧ (∀ l, D l ≤ 0) ∧
      Integrable (fun ω => D (nu K 0 ω)) (σ n) ∧
      (∫ ω, |F ω - D (nu K 0 ω)| ∂σ n) < ε := by
  obtain ⟨D,hD,hd,ha⟩ := approx hi hf he
  have hg : Integrable (fun ω => min (D (nu K 0 ω)) 0) (σ n) :=
    hd.inf (integrable_const 0)
  refine ⟨fun l => min (D l) 0,hD.min continuous_const,fun _ => min_le_right _ _,hg,
    lt_of_le_of_lt (integral_mono_ae (hi.sub hg).abs (hi.sub hd).abs ?_) ha⟩
  filter_upwards [hs] with ω hω
  simp only [Pi.sub_apply]
  rcases le_total (D (nu K 0 ω)) 0 with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,sub_zero,abs_of_nonpos hω,abs_of_nonpos (sub_nonpos.mpr (hω.trans h))]
    linarith only [h]

end Planar.ICX
