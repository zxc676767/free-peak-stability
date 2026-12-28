import PKMoments
import LDQuantile
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PRate
open Dimension NP NJ Ref
variable {s c t : ℝ} {B L : ℝ → ℝ} {l : JD.Test PI.Z}

variable {w ξ : Dir 2 → ℝ}
attribute [local instance] LB.unit_prob

def Uniform (w ξ : Dir 2 → ℝ) :=
  ∀ φ : ℝ → ℝ, Continuous φ →
    (∫ ω, w ω*φ (ξ ω) ∂σ 2)=(∫ ω, w ω ∂σ 2)*(∫ x, φ x ∂LB.unit)

/-- Even the formulation using real-valued integrals with continuous
test functions entails integrability of each weighted test. -/
theorem Uniform.integrable (hu : Uniform w ξ) (hw : Integrable w (σ 2))
    (hn : ∀ᵐ ω ∂σ 2, 0≤w ω) {φ : ℝ → ℝ} (hc : Continuous φ) :
    Integrable (fun ω => w ω*φ (ξ ω)) (σ 2) := by
  by_cases hz : (∫ ω, w ω ∂σ 2)=0
  · apply (integrable_const (μ:=σ 2) (0:ℝ)).congr
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hw).mp hz] with ω hω
    change w ω=0 at hω
    rw [hω,zero_mul]
  have hi : Integrable φ LB.unit := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let a := 1-(∫ x, φ x ∂LB.unit)
  have he := hu (fun x => φ x+a) (hc.add continuous_const)
  have he' : (∫ x, φ x+a ∂LB.unit)=1 := by
    rw [integral_add hi (integrable_const _),integral_const]
    simp [Measure.real,a]
  rw [he',mul_one] at he
  have hj : Integrable (fun ω => w ω*(φ (ξ ω)+a)) (σ 2) := by
    by_contra h
    rw [integral_undef h] at he
    exact hz he.symm
  refine (hj.sub (hw.mul_const a)).congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.sub_apply,mul_add,add_sub_cancel_right]

end Planar.PRate