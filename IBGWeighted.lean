import IBGOuter
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBG
open Dimension NP NJ IBF
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}
variable {ε δ : ℝ}

variable {μ : Measure (Dir n)} {w : Dir n → ℝ}

def approx (K : Set (Space n)) (p : Space n) (ε : ℝ) (ω : Dir n) :=
  smooth K p ε (point K ω - p)

theorem approx_le (hk : PR.Solid K) (hi : 0∈interior K) (p : Space n) (he : 0≤ε)
    (ω : Dir n) : approx K p ε ω ≤ IBF.xi K p ω :=
  smooth_bound hk (point_mem hk hi ω) p he

theorem approx_continuous (hk : PR.Solid K) (hi : 0∈interior K) (hp : p∈K) (he : 0<ε) :
    Continuous (approx K p ε) :=
  (smooth_data hk hp he).1.comp ((point_continuous hk hi).sub continuous_const)

theorem approx_limit (hk : PR.Solid K) (hi : 0∈interior K) (hp : p∈K) (ω : Dir n) :
    Tendsto (fun ε => approx K p ε ω) (𝓝[>] (0:ℝ)) (𝓝 (IBF.xi K p ω)) :=
  smooth_limit hk hp (point_mem hk hi ω)

theorem approx_diff (hk : PR.Solid K) (hi : 0∈interior K) (p : Space n) (he : 0≤ε)
    (ω : Dir n) : |approx K p ε ω - IBF.xi K p ω| ≤ 1 := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (approx_le hk hi p he ω))]
  exact (sub_le_self _ (gauge_nonneg _)).trans (xi_range hk hi p ω).2

/-- Arbitrary integrable weight, with no lower bound on the size of the zero stratum. -/
theorem weighted (hk : PR.Solid K) (hi : 0∈interior K) (hp : p∈K)
    (hw : Integrable w μ) :
    Tendsto (fun ε => ∫ ω, |w ω * approx K p ε ω - w ω * IBF.xi K p ω| ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  conv_rhs => rw [← integral_zero (Dir n) ℝ (μ:=μ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => |w ω|)
    ?_ ?_ hw.abs ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have h := hw.aestronglyMeasurable.aemeasurable
    have h₁ := (approx_continuous hk hi hp hε).measurable.aemeasurable (μ:=μ)
    have h₂ := (xi_measurable hk hi hp).aemeasurable (μ:=μ)
    exact (continuous_abs.measurable.comp_aemeasurable
      ((h.mul h₁).sub (h.mul h₂))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs,abs_abs,← mul_sub,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (approx_diff hk hi p (le_of_lt hε) ω)
  apply Eventually.of_forall
  intro ω
  simpa only [sub_self,abs_zero] using
    (((approx_limit hk hi hp ω).const_mul (w ω)).sub_const (w ω * IBF.xi K p ω)).abs

end Planar.IBG
