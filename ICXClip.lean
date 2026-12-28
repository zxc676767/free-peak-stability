import ICWClosed
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICX
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p : Space n}
  {F G : Dir n → ℝ} {D : Dual n → ℝ} {ε : ℝ}

/-- A nonpositive barrier with prescribed zero set on the dual space. -/
def barrier (p : Space n) (m : ℕ) (l : Dual n) := -(m:ℝ)*|l p-1|

theorem barrier_cont (p : Space n) (m : ℕ) : Continuous (barrier p m) :=
  continuous_const.mul (((ContinuousLinearMap.apply ℝ ℝ p).continuous.sub continuous_const).abs)

theorem barrier_nonpos (p : Space n) (m : ℕ) (l : Dual n) : barrier p m l ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (abs_nonneg _)

theorem barrier_limit (l : Dual n) {a : ℝ} (ha : l p = 1 → 0 ≤ a) :
    ∀ᶠ m in atTop, barrier p m l ≤ a := by
  by_cases h : l p = 1
  · exact Eventually.of_forall fun m => (barrier_nonpos p m l).trans (ha h)
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (-a/|l p-1|))] with m hm
  rw [barrier,neg_mul]
  exact neg_le.mp ((div_le_iff₀ hp).mp hm)

/-- Clipping the target itself has vanishing L1 cost. -/
theorem barrier_cost_limit (hi : Integrable F (σ n))
    (hs : ∀ᵐ ω ∂σ n, nu K 0 ω p = 1 → 0 ≤ F ω) :
    Tendsto (fun m => ∫ ω, max (barrier p m (nu K 0 ω) - F ω) 0 ∂σ n)
      atTop (𝓝 0) := by
  conv_rhs => rw [←integral_zero (Dir n) ℝ (μ:=σ n)]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => |F ω|)
    (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_) hi.abs ?_
  · have hm := (barrier_cont p m).measurable.comp_aemeasurable (nu_meas K 0)
    exact ((hm.sub hi.aemeasurable).max aemeasurable_const).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [barrier_nonpos p m (nu K 0 ω),neg_le_abs (F ω)])
      (abs_nonneg _)
  filter_upwards [hs] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [barrier_limit _ hω] with m hm
  exact (max_eq_right (sub_nonpos.mpr hm)).symm

theorem barrier_cost_int (hi : Integrable F (σ n))
    (p : Space n) (K : Set (Space n)) (m : ℕ) :
    Integrable (fun ω => max (barrier p m (nu K 0 ω) - F ω) 0) (σ n) := by
  refine hi.abs.mono' ?_ ?_
  · have hm := (barrier_cont p m).measurable.comp_aemeasurable (nu_meas K 0)
    exact ((hm.sub hi.aemeasurable).max aemeasurable_const).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [barrier_nonpos p m (nu K 0 ω),neg_le_abs (F ω)])
      (abs_nonneg _)

theorem clipped_int (hi : Integrable (fun ω => D (nu K 0 ω)) (σ n)) (p : Space n) (m : ℕ) :
    Integrable (fun ω => max (D (nu K 0 ω)) (barrier p m (nu K 0 ω))) (σ n) := by
  have hm := (barrier_cont p m).measurable.comp_aemeasurable (nu_meas K 0)
  refine hi.abs.mono' ((hi.aemeasurable.max hm).aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(neg_abs_le _).trans (le_max_left _ _),max_le (le_abs_self _)
    ((barrier_nonpos p m _).trans (abs_nonneg _))⟩

theorem clip_bound (a b c : ℝ) : |a - max b c| ≤ |a-b| + max (c-a) 0 := by
  rcases le_total c b with h|h
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (le_max_right _ _)
  rw [max_eq_right h,abs_le]
  constructor
  · linarith only [abs_nonneg (a-b),le_max_left (c-a) 0]
  · linarith only [h,le_abs_self (a-b),le_max_right (c-a) 0]

end Planar.ICX
