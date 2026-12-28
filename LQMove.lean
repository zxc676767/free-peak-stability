import LQSlope

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise NNReal
namespace Planar.LQ
open Dimension

variable {n : ℕ} {r R t s u v a b c D ε ρ : ℝ}
  {A C : Set (Space n)} {x y z w : Space n} {X F : Space n → Space n}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {K : ℝ≥0} {Y : ℝ → Ω → Space n} {V : Ω → Space n}


def osc (F : Space n → Space n) (Y : ℝ → Ω → Space n) (s : ℝ) (ω : Ω) :=
  ‖F (Y s ω)-F (Y 0 ω)‖

theorem movement (hF : LipschitzWith K F) (hD : 0≤D)
    (hY : ∀ z, Measurable (Y z))
    (hy : ∀ z t, ∀ ω, Y z ω - Y t ω = (z-t) • V ω)
    (hV : ∀ᵐ ω ∂μ, ‖V ω‖≤D)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ ω ∂μ, DifferentiableAt ℝ F (Y t ω))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, (∫ ω, ‖fderiv ℝ F (Y t ω)‖ ∂μ) ≤ b) :
    (∫ ω, ‖F (Y 1 ω)-F (Y 0 ω)‖ ∂μ) ≤ D*b := by
  have hm := hF.continuous.measurable
  have hb' (z t : ℝ) (ω : Ω) (hω : ‖V ω‖≤D) :
      ‖F (Y z ω)-F (Y t ω)‖ ≤ K*(|z-t| * D) := by
    apply hF.norm_sub_le_of_le
    rw [hy,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
  have hi (z t : ℝ) : Integrable (fun ω => ‖F (Y z ω)-F (Y t ω)‖) μ := by
    refine (integrable_const (K*(|z-t| * D))).mono'
      ((hm.comp (hY z)).sub (hm.comp (hY t))).norm.aestronglyMeasurable ?_
    filter_upwards [hV] with ω hω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hb' z t _ hω

  let G := fun t => ∫ ω, osc F Y t ω ∂μ
  have hc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro t
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => K*((|t|+1)*D)) (Eventually.of_forall fun z => (hi z 0).1) ?_
      (integrable_const _) ?_
    · filter_upwards [continuous_abs.continuousAt.eventually
        (eventually_lt_nhds (lt_add_one |t|))] with z hz
      filter_upwards [hV] with ω hω
      rw [Real.norm_of_nonneg (show 0≤osc F Y z ω from norm_nonneg _)]
      have h := hb' z 0 _ hω
      rw [sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_of_lt hz) hD)
        (by positivity))
    apply Eventually.of_forall
    intro ω
    have hc' : Continuous (fun z => Y z ω) := by
      have he : (fun z => Y z ω) = fun z => z • V ω+Y 0 ω := by
        funext z
        rw [← sub_eq_iff_eq_add,hy,sub_zero]
      rw [he]
      fun_prop
    exact ((hF.continuous.comp hc').sub continuous_const).norm.continuousAt
  have h0 : G 0 ≤ (0:ℝ)*(D*b) := by simp [G,osc]
  have hlim : G 1 ≤ (1:ℝ)*(D*b) := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (B:=fun t => t*(D*b))
      (B':=fun _ => D*b) hc.continuousOn h0 (by fun_prop)
      (fun x _ => by simpa using ((hasDerivAt_id' x).mul_const (D*b)).hasDerivWithinAt)
      ?_ (right_mem_Icc.mpr zero_le_one)

    intro t ht r hr
    have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    have h₁ := slopeN_limit hF hY (fun z => hy z t) hV (hd t ht')
    have hg : Integrable (fun ω => ‖fderiv ℝ F (Y t ω)‖) μ := by
      apply (integrable_const (K:ℝ)).mono'
        ((measurable_fderiv ℝ F).comp (hY t)).norm.aestronglyMeasurable
      exact Eventually.of_forall fun _ => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_fderiv_le_of_lipschitz ℝ hF
    have h₂ : (∫ ω, ‖fderiv ℝ F (Y t ω) (V ω)‖ ∂μ) < r := by
      refine lt_of_le_of_lt ?_ hr
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb t ht') hD)
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hg.const_mul D) ?_
      filter_upwards [hV] with ω hω
      rw [mul_comm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,h₁.eventually (eventually_lt_nhds h₂)] with z hz hz'
    have hp := sub_pos.mpr (show t<z from hz)
    refine lt_of_le_of_lt ?_ hz'
    rw [slope_def_field]
    simp only [slopeN,slope_def_module,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    unfold G
    rw [integral_const_mul,← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [← integral_sub (show Integrable (osc F Y z) μ from hi z 0)
      (show Integrable (osc F Y t) μ from hi t 0)]
    refine integral_mono ((hi z 0).sub (hi t 0)) (hi z t) (fun ω => ?_)
    have hw := norm_sub_norm_le (F (Y z ω)-F (Y 0 ω)) (F (Y t ω)-F (Y 0 ω))
    rw [sub_sub_sub_cancel_right] at hw
    exact hw
  rwa [one_mul] at hlim

end Planar.LQ
