import ICXSign
import IBFJoint
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICX
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p : Space n}
  {F G : Dir n → ℝ} {D : Dual n → ℝ} {ε : ℝ}

open IBF

theorem pair_bound (a b c d z : ℝ) (hz : z∈Icc (0:ℝ) 1) :
    |(a+z*b)-(c+z*d)| ≤ |a-c| + |b-d| := by
  rw [show a+z*b-(c+z*d) = (a-c)+z*(b-d) by ring]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_nonneg hz.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hz.2

theorem combine_int (hk : PR.Solid K) (hz : 0∈interior K) (hp : p∈K)
    (hi : Integrable F (σ n)) (hj : Integrable G (σ n)) :
    Integrable (fun ω => F ω + IBF.xi K p ω * G ω) (σ n) := by
  have hm := xi_measurable hk hz hp
  refine hi.add (hj.bdd_mul hm.aestronglyMeasurable ⟨1,fun ω => ?_⟩)
  rw [Real.norm_eq_abs,abs_of_nonneg (xi_range hk hz p ω).1]
  exact (xi_range hk hz p ω).2

theorem approx_pair (hk : PR.Solid K) (hz : 0∈interior K) (hp : p∈K)
    (hi : Integrable F (σ n)) (hf : Factored K F)
    (hj : Integrable G (σ n)) (hg : Factored K G)
    (hs : ∀ᵐ ω ∂(σ n).restrict (supportMask K p), 0 ≤ F ω)
    (ht : ∀ᵐ ω ∂σ n, G ω ≤ 0) (he : 0<ε) :
    ∃ D E : Dual n → ℝ, Continuous D ∧ Continuous E ∧ (∀ l, l p = 1 → 0 ≤ D l) ∧
      (∀ l, E l ≤ 0) ∧ Integrable (fun ω => D (nu K 0 ω)) (σ n) ∧
      Integrable (fun ω => E (nu K 0 ω)) (σ n) ∧
      (∫ ω, |(F ω + IBF.xi K p ω * G ω) -
        (D (nu K 0 ω) + IBF.xi K p ω * E (nu K 0 ω))| ∂σ n) < ε := by
  obtain ⟨D,hD,hD',hd,ha⟩ := approx_mask hk hz hi hf hs (half_pos he)
  obtain ⟨E,hE,hE',he',hb⟩ := approx_nonpos hj hg ht (half_pos he)
  refine ⟨D,E,hD,hE,hD',hE',hd,he',?_⟩
  have h₁ := combine_int hk hz hp hi hj
  have h₂ := combine_int hk hz hp hd he'
  refine lt_of_le_of_lt (integral_mono_ae (h₁.sub h₂).abs
    ((hi.sub hd).abs.add (hj.sub he').abs) ?_) ?_
  · exact Eventually.of_forall fun ω => pair_bound _ _ _ _ _ (xi_range hk hz p ω)
  erw [integral_add (hi.sub hd).abs (hj.sub he').abs]
  exact (add_lt_add ha hb).trans_eq (add_halves ε)

end Planar.ICX
