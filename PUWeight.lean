import PQResult
import PRateResult
import PSBase

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PU
open Dimension NP NJ KY LD LY OD
variable {K : Profile₂} {p q : Dual 2} {x : Space 2}
  {s A B : ℝ} {l₀ : JD.Test PI.Z} {F L : ℝ → ℝ}

def weight (K : Profile₂) (p : Dual 2) (ω : Dir 2) :=
  if normal K ω=p then (K.r ω)^2 else 0

theorem weight_nn (K : Profile₂) (p : Dual 2) : ∀ᵐ ω ∂σ 2, 0 ≤ weight K p ω := by
  filter_upwards with ω
  unfold weight
  split_ifs <;> positivity

theorem weight_int (K : Profile₂) (p : Dual 2) : Integrable (weight K p) (σ 2) := by
  have hn := norm_meas K
  refine ((PM.radial_weight K).int.indicator
    (hn.measurable_mk (measurableSet_singleton p))).congr ?_
  filter_upwards [hn.ae_eq_mk] with ω hω
  simp only [weight,indicator,mem_preimage,mem_singleton_iff,hω]

def coord (K : Profile₂) (x : Space 2) (q : Dual 2) (A B : ℝ) (ω : Dir 2) :=
  PE.axis q x A B (PJ.location K ω)

theorem uniform (hp : p ∈ bodyPolar K.body) (hx : x ∈ K.body) (hpx : p x = 1) :
    ∃ (q : Dual 2) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
      PRate.Uniform (weight K p) (coord K x q A B) := by
  obtain ⟨q,A,B,hA,hB,h⟩ := PQ.axis_uniform hp hx hpx
  refine ⟨q,A,B,hA,hB,?_⟩
  intro φ hφ
  refine Eq.trans (integral_congr_ae ?_) (h φ hφ)
  filter_upwards with ω
  by_cases hω : normal K ω=p <;> simp [weight,hω,coord]

private theorem half : (∫ t : ℝ, t ∂LB.unit) = 1/2 := by
  have h := LB.twice_mass
  rw [integral_const_mul] at h
  linarith only [h]

theorem moment (hs : 0<1+((2:ℕ):ℝ)*s)
    (hu : PRate.Uniform (weight K p) (coord K x q A B))
    (hwall : 0 ≤ ∫ ω in normal K ⁻¹' {p},
      PK.excess s K x l₀ ω*((K.r ω)^2*PE.axis q x A B (PJ.location K ω)) ∂σ 2) :
    (∫ ω, weight K p ω ∂σ 2)*PK.pivot s K x l₀/2 ≤
      ∫ ω, weight K p ω*coord K x q A B ω*((1+2*s)/2*PK.moment s l₀ ω) ∂σ 2 := by
  let f := fun ω => weight K p ω * coord K x q A B ω
  let c := PK.pivot s K x l₀
  have hi : Integrable f (σ 2) :=
    hu.integrable (weight_int K p) (weight_nn K p) (φ:=fun t => t) continuous_id
  have he : c * (∫ ω, f ω ∂σ 2) = (∫ ω, weight K p ω ∂σ 2)*c/2 := by
    unfold f
    rw [hu (fun t => t) continuous_id,half]
    ring
  have hm := (PK.moment_int hs l₀ hi).const_mul ((1+2*s)/2)
  have h₁ : 0 ≤ ∫ ω, (1+2*s)/2*(PK.moment s l₀ ω*f ω)-c*f ω ∂σ 2 := by
    rw [← PM.fiber_integral] at hwall
    refine hwall.trans_eq (integral_congr_ae ?_)
    filter_upwards with ω
    by_cases hω : normal K ω=p
    · simp only [if_pos hω,PK.excess,c,f,weight,coord,sub_mul,mul_assoc]
    simp [f,weight,hω]
  rw [integral_sub hm (hi.const_mul c),integral_const_mul c,he,sub_nonneg] at h₁
  refine h₁.trans_eq (integral_congr_ae ?_)
  filter_upwards with ω
  change _ = f ω * _
  simp only [mul_assoc,mul_left_comm,mul_comm]

end Planar.PU
