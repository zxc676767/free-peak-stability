import LJAverage
import Mathlib.Analysis.Calculus.Rademacher

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise NNReal
namespace Planar.LQ
open Dimension

variable {n : ℕ} {r R t s u v a b c D ε ρ : ℝ}
  {A C : Set (Space n)} {x y z w : Space n} {X F : Space n → Space n}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {K : ℝ≥0} {Y : ℝ → Ω → Space n} {V : Ω → Space n}

def slopeN (F : Space n → Space n) (Y : ℝ → Ω → Space n) (t s : ℝ) (ω : Ω) :=
  ‖slope (fun z => F (Y z ω)) t s‖

omit [MeasurableSpace Ω] in
theorem slopeN_bound (hF : LipschitzWith K F) (ht : t<s)
    (hy : ∀ z, ∀ ω, Y z ω - Y t ω = (z-t) • V ω)
    {ω : Ω} (hV : ‖V ω‖≤D) :
    slopeN F Y t s ω ≤ K*D := by
  have hp := sub_pos.mpr ht
  rw [slopeN,slope_def_module,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  refine (mul_le_mul_of_nonneg_left (hF.norm_sub_le _ _) (inv_nonneg.mpr hp.le)).trans ?_
  rw [hy,norm_smul,Real.norm_of_nonneg hp.le,mul_left_comm,inv_mul_cancel_left₀ hp.ne']
  exact mul_le_mul_of_nonneg_left hV (by positivity)

theorem slopeN_limit (hF : LipschitzWith K F)
    (hY : ∀ z, Measurable (Y z)) (hy : ∀ z, ∀ ω, Y z ω - Y t ω = (z-t) • V ω)
    (hV : ∀ᵐ ω ∂μ, ‖V ω‖≤D) (hd : ∀ᵐ ω ∂μ, DifferentiableAt ℝ F (Y t ω)) :
    Tendsto (fun s => ∫ ω, slopeN F Y t s ω ∂μ) (𝓝[>] t)
      (𝓝 (∫ ω, ‖fderiv ℝ F (Y t ω) (V ω)‖ ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => K*D) ?_ ?_
    (integrable_const _) ?_

  · filter_upwards with s
    have hm := hF.continuous.measurable
    change AEStronglyMeasurable (fun ω => slopeN F Y t s ω) μ
    simp only [slopeN,slope_def_module]
    exact (((measurable_const (a:=(s-t)⁻¹)).smul ((hm.comp (hY s)).sub
      (hm.comp (hY t)))).norm).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hV] with ω hω
    rw [Real.norm_of_nonneg (show 0≤slopeN F Y t s ω from norm_nonneg _)]
    exact slopeN_bound hF hs hy hω
  filter_upwards [hd] with ω hω
  have h : HasDerivAt (fun s => Y s ω) (V ω) t := by
    have he : (fun s => Y s ω) = fun s => Y t ω + (s-t) • V ω := by
      funext s
      rw [← hy]
      abel
    rw [he]
    simpa only [one_smul] using ((((hasDerivAt_id' t).sub_const t).smul_const
      (V ω)).const_add (Y t ω))
  have hw := hω.hasFDerivAt.comp_hasDerivAt t h
  exact ((hasDerivAt_iff_tendsto_slope.mp hw).norm.mono_left (nhdsGT_le_nhdsNE t))

theorem grad_int (hF : LipschitzWith K F) {ν : Measure (Space n)} [IsFiniteMeasure ν] :
    Integrable (fun x => ‖fderiv ℝ F x‖) ν := by
  apply (integrable_const (K:ℝ)).mono' (measurable_fderiv ℝ F).norm.aestronglyMeasurable
  exact Eventually.of_forall fun _ => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_fderiv_le_of_lipschitz ℝ hF

end Planar.LQ
