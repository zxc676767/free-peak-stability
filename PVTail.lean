import FGQuantileMax
import LDQuantile
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace Planar.PV
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {E : ℝ → Set Ω} {F B L : ℝ → ℝ} {s c : ℝ}

private def tail (Z : Ω → ℝ) (n : ℕ) (ω : Ω) := max (1-(n:ℝ)*Z ω) 0

private theorem tail_int (hi : Integrable Z μ) (n : ℕ) : Integrable (tail Z n) μ :=
  ((integrable_const (1:ℝ)).sub (hi.const_mul (n:ℝ))).sup (integrable_const 0)

private theorem tail_small (hi : Integrable Z μ) (hp : ∀ᵐ ω ∂μ, 0<Z ω) :
    Tendsto (fun n => ∫ ω, tail Z n ω ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℝ (μ:=μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (tail_int hi n).aestronglyMeasurable) (integrable_const 1) ?_ ?_
  · intro n
    filter_upwards [hp] with ω hω
    rw [tail,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (by positivity)) zero_le_one
  filter_upwards [hp] with ω hω
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  exact (max_eq_right (sub_nonpos.mpr hn)).symm

private theorem small_event (hi : Integrable Z μ) (A : Set Ω) (n : ℕ) :
    μ.real A ≤ (∫ ω, tail Z n ω ∂μ) + (n:ℝ)*(∫ ω in A, Z ω ∂μ) := by
  have ht := tail_int hi n
  calc
    μ.real A = ∫ _ in A, (1:ℝ) ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_one]
    _ ≤ ∫ ω in A, tail Z n ω + (n:ℝ)*Z ω ∂μ := by
      refine integral_mono (integrable_const (1:ℝ)) (ht.integrableOn.add
        ((hi.const_mul (n:ℝ)).integrableOn)) ?_
      intro ω
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    _ ≤ _ := by
      rw [integral_add ht.integrableOn ((hi.const_mul (n:ℝ)).integrableOn),integral_const_mul]
      exact add_le_add_right (setIntegral_le_integral ht
        (Eventually.of_forall fun ω => le_max_right _ _) (s:=A)) _

theorem lower_limit (h : FG.QuantileData μ Z E F) (hp : ∀ᵐ ω ∂μ, 0<Z ω) :
    Tendsto F (𝓝[Icc (-1:ℝ) 1] (-1)) (𝓝 0) := by
  have hh : Tendsto (fun c : ℝ => c) (𝓝[Icc (-1:ℝ) 1] (-1)) (𝓝 (-1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hm : Tendsto (fun c => μ.real (E c)) (𝓝[Icc (-1:ℝ) 1] (-1)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := ((tail_small h.int hp).eventually_lt_const (half_pos hε)).exists
    have ht : Tendsto (fun c : ℝ => (n:ℝ)*((1+c)/2)) (𝓝[Icc (-1:ℝ) 1] (-1)) (𝓝 0) := by
      simpa using ((hh.const_add 1).div_const 2).const_mul (n:ℝ)
    filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const (half_pos hε)] with c hc hc'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
    have hu := small_event h.int (E c) n
    rw [h.bias c hc] at hu
    linarith only [hu,hn,hc']
  have ht := (((hm.const_mul 2).sub_const 1).sub hh)
  rw [show (2:ℝ)*0-1-(-1)=0 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (h.formula c hc).symm

end Planar.PV
