import MGResult
import LDVariation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

theorem jensen {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E}
    (hp : 0 < μ.real univ) (hi : Integrable f μ) (hs : Integrable (fun x => ‖f x‖^2) μ) :
    ‖∫ x, f x ∂μ‖^2 ≤ μ.real univ * ∫ x, ‖f x‖^2 ∂μ := by
  let m := μ.real univ
  let a := ∫ x, ‖f x‖ ∂μ
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans ?_
  have h := integral_mono (hi.norm.const_mul (2*m*a))
    ((hs.const_mul (m^2)).add (integrable_const (a^2))) (fun x => ?_)
  · simp only [Pi.add_apply] at h
    rw [integral_const_mul,integral_add (hs.const_mul _) (integrable_const _),
      integral_const_mul,integral_const,smul_eq_mul] at h
    change 2*m*a*a ≤ m^2*(∫ x, ‖f x‖^2 ∂μ) + m * a^2 at h
    change a^2 ≤ m * _
    apply le_of_mul_le_mul_left _ hp
    change m*a^2 ≤ m*(m*_)
    linarith only [h]
  change 2*m*a*‖f x‖ ≤ m^2*‖f x‖^2 + a^2
  linarith only [sq_nonneg (m*‖f x‖-a)]

theorem line_ftc {f g : ℝ → Space n} (hf : LipschitzWith L f)
    (hab : a ≤ b) (hg : Measurable g)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt f (g t) t) :
    IntegrableOn g (Ioc a b) ∧ (∫ t in Ioc a b, g t) = f b - f a := by
  let μ := volume.restrict (Ioc a b)
  have hi : Integrable (fun t => f (t+0)) μ := by
    simp only [add_zero,μ]
    exact (hf.continuous.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hL (t : ℝ) : LipschitzOnWith (Real.nnabs (L:ℝ)) (fun u => f (t+u))
      (ball (0:ℝ) 1) := by
    intro x _ y _
    simpa using (show edist (f (t+x)) (f (t+y)) ≤ (L:ℝ≥0∞) * edist (t+x) (t+y) from hf _ _)
  have hd' : ∀ᵐ t ∂μ, HasDerivAt (fun u => f (t+u)) (g t) (0:ℝ) := by
    filter_upwards [hd] with t ht
    simpa [Function.comp_def] using ht.scomp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add t) (add_zero t).symm
  obtain ⟨hgi,hg'⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (μ:=μ) (F:=fun u t => f (t+u)) (bound:=fun _ => (L:ℝ))
    (zero_lt_one : (0:ℝ)<1) (Eventually.of_forall fun _ =>
      (hf.continuous.comp (continuous_id'.add continuous_const)).aestronglyMeasurable)
      hi hg.aestronglyMeasurable (Eventually.of_forall hL) (integrable_const _) hd'
  have h (z : ℝ) : HasDerivAt (fun u => ∫ t in (0:ℝ)..z+u, f t) (f z) 0 := by
    have ht := intervalIntegral.integral_hasDerivAt_right
      (hf.continuous.intervalIntegrable 0 z)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
    simpa [Function.comp_def] using ht.scomp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add z) (add_zero z).symm
  refine ⟨hgi,hg'.unique ?_⟩
  have hq := (h b).sub (h a)
  have he : (fun u => (∫ t in (0:ℝ)..b+u, f t) - (∫ t in (0:ℝ)..a+u, f t)) =
      (fun u => ∫ t, f (t+u) ∂μ) := by
    funext u
    rw [intervalIntegral.integral_interval_sub_left (hf.continuous.intervalIntegrable _ _)
      (hf.continuous.intervalIntegrable _ _),← intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le hab]
  rwa [he] at hq

end Planar.NJ

