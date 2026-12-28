import IACObstacle
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}

variable {E : Dir n → ℝ}
theorem remainder_int [Nontrivial (Space n)] (hs : PR.Solid C) (hz : 0∈interior C)
    (hf : Integrable F (σ n)) (he : Integrable E (σ n))
    (hc : Continuous D) (hb : ∀ p∈bodyPolar C, |D p|≤A) (x : Space n) (δ : ℝ) :
    Integrable (remainder C x δ D F E) (σ n) :=
  (((violation_integrable hs hz (field_integrable hs hz hc hb).1 x δ).sub
    (obstacle_integrable hs hz hf x δ)).sub he).pos_part

theorem remainder_limit [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x)) (ha : 0<A) (hc : Continuous D)
    (hb : ∀ᶠ j in atTop, 0∈interior (S j) ∧ ∀ p∈bodyPolar (S j), |D p|≤A)
    (hf : Integrable F (σ n)) (he : Integrable E (σ n)) (he' : ∀ᵐ ω ∂σ n, 0≤E ω)
    (hsign : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → F ω ≤ field K D ω+E ω) :
    Tendsto (fun j => ∫ ω, remainder (S j) (Z j) (d j) D F E ω ∂σ n) atTop (𝓝 0) := by
  rw [← integral_zero (Dir n) ℝ (μ:=σ n)]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => |F ω|+A)
    ?_ ?_ (hf.abs.add (integrable_const _)) ?_
  · filter_upwards [hb] with j hj
    exact (remainder_int (hs j) hj.1 hf he hc hj.2 _ _).aestronglyMeasurable
  · filter_upwards [hb] with j hj
    filter_upwards [field_bound (hs j) hj.1 hj.2,he'] with ω hw hω
    rw [Real.norm_eq_abs,abs_of_nonneg (remainder_nonneg _)]
    refine (remainder_bound hω).trans (max_le ?_ (by positivity))
    linarith only [le_abs_self (F ω),(abs_le.mp hw).1,hω]
  filter_upwards [(hS.normals hk hs hi).1,sphere_touch hk hi,he',hsign] with ω hw hω h₀ h₁
  exact remainder_point hd ht hZ hc hw ((sup_mem hk hx _).trans_eq hω.support) h₀ h₁

end Planar.IAC
