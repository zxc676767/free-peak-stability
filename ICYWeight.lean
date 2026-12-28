import ICYResult
import ICXWeight
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICY
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p z x : Space n}
  {F R : Dir n → ℝ} {s c b ε : ℝ} {W : NJ.Edge n}

/-- Passing to the weighted YJ residual multiplies the entire optimal
field by the same radial power, without changing the contact test. -/
theorem weighted_trial (hk : PR.Solid K) (hz : 0∈interior K)
    (F : Dir n → ℝ) (b : ℝ) (x p : Space n) (s c : ℝ) (ω : Dir n) :
    trial K p s c (YJ.residual K F b x) ω =
      OP.power K ω * trial K p s c (raw K F b x) ω := by
  have h (u : ℝ) : max (OP.power K ω * u) 0 = OP.power K ω * max u 0 := by
    rw [mul_max_of_nonneg _ _ (ICX.radial_pos hk hz ω).le,mul_zero]
  by_cases he : ω∈supportMask K p <;>
    simp only [trial,IDE.alpha,IDE.Npart,IDE.Zpart,slope,IDE.gamma,Set.indicator,
      mem_compl_iff,he,not_true,not_false_eq_true,if_true,if_false,
      residual_eq,←mul_neg,h] <;> ring

theorem weighted_approx (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (hz : 0∈interior K) (hp : p∈K)
    (hi : Integrable F (σ n)) (hf : ICX.Factored K F) (b : ℝ) (x : Space n)
    (he : 0<ε) :
    ∃ D E : Dual n → ℝ, Continuous D ∧ Continuous E ∧ (∀ l, l p = 1 → 0 ≤ D l) ∧
      (∀ l, E l ≤ 0) ∧ Integrable (fun ω => D (nu K 0 ω)) (σ n) ∧
      Integrable (fun ω => E (nu K 0 ω)) (σ n) ∧
      (∫ ω, |trial K p s c (YJ.residual K F b x) ω -
        OP.power K ω * (D (nu K 0 ω) + IBF.xi K p ω * E (nu K 0 ω))| ∂σ n) < ε := by
  obtain ⟨M,hM,hm⟩ := ICX.weight_control hk hz
  obtain ⟨ht,ha⟩ := raw_approx hn hs hc hk hz hp hi hf b x
  obtain ⟨D,E,hD,hE,hD',hE',hd,he',hh⟩ := ha _ (div_pos he hM)
  refine ⟨D,E,hD,hE,hD',hE',hd,he',?_⟩
  have hu := hm _ (ht.sub (ICX.combine_int hk hz hp hd he'))
  rw [ICX.weight_integral hk hz] at hu
  refine lt_of_eq_of_lt ?_ (hu.trans_lt ((lt_div_iff₀' hM).mp hh))
  apply integral_congr_ae
  filter_upwards with ω
  rw [weighted_trial hk hz,←mul_sub,abs_mul,abs_of_pos (ICX.radial_pos hk hz ω)]
  rfl

end Planar.ICY
