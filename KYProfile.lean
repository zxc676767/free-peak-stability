import KYHausdorff
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.KY
open Planar.JD Planar.JD.Product

variable {P : Type*} [MeasurableSpace P] {σ : Measure P}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ω : P → E}

/-- Radial profiles in coordinates relative to the common interior
reference point. -/
structure Profile (σ : Measure P) (ω : P → E) where
  body : Set E
  hc : Convex ℝ body
  hi : 0 ∈ interior body
  hk : IsCompact body
  r : P → ℝ
  ray : ∀ᵐ y ∂σ, 0 < r y ∧ r y • ω y ∈ body ∧ r y • ω y ∉ interior body

namespace Profile
variable (H : Profile σ ω)

theorem nonempty : H.body.Nonempty := ⟨0,interior_subset H.hi⟩

theorem lower (hω : ∀ᵐ y ∂σ, ‖ω y‖ = 1) :
    ∃ m > (0:ℝ), ∀ᵐ y ∂σ, m ≤ H.r y := by
  obtain ⟨m,hm,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp H.hi)
  refine ⟨m,hm,?_⟩
  filter_upwards [H.ray,hω] with y hy hy'
  by_contra! h
  apply hy.2.2
  apply interior_maximal hb Metric.isOpen_ball
  simpa [Metric.mem_ball,norm_smul,hy',abs_of_pos hy.1] using h

theorem uniform (G : ℕ → Profile σ ω) (hω : ∀ᵐ y ∂σ, ‖ω y‖ = 1)
    (h : Tendsto (fun j => Metric.hausdorffDist H.body (G j).body) atTop (𝓝 0)) :
    UniformAE σ (fun j => (G j).r) H.r := by
  obtain ⟨m,hm,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp H.hi)
  obtain ⟨B,hB⟩ := H.hk.exists_bound_of_continuousOn continuous_id.continuousOn
  let M := |B|+1
  have hp : 0 < M := by unfold M; positivity
  intro ε he
  let η := min (m/2) ((ε/M)/(2/m))
  have hη : 0 < η := by unfold η; positivity
  have hle : (η*(2/m))*M ≤ ε :=
    (le_div_iff₀ hp).mp ((le_div_iff₀ (by positivity : 0 < 2/m)).mp (min_le_right _ _))
  filter_upwards [h.eventually_lt_const hη] with j hj
  have hf := Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded H.nonempty
    (G j).nonempty H.hk.isBounded (G j).hk.isBounded
  have h₁ : Near H.body (G j).body η := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hj hf
    exact ⟨y,hy,hxy.le⟩
  have h₂ : Near (G j).body H.body η := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hy hj hf
    exact ⟨x,hx,by rw [dist_comm]; exact hxy.le⟩
  filter_upwards [H.ray,(G j).ray,hω] with y hy hy' hw
  have hyM : H.r y ≤ M := by
    have hm' := hB _ hy.2.1
    simp only [id_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hy.1,hw,mul_one] at hm'
    exact hm'.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  exact (radius_error h₁ h₂ hm hη.le (min_le_left _ _) hb H.hc H.hi
    (G j).hc (G j).hi hy.1 hy.2.1 hy.2.2 hy'.1 hy'.2.1 hy'.2.2 hyM).trans hle

variable [FiniteDimensional ℝ E]

def support : C(E,ℝ) := Classical.choose (support_of_body H.hc H.hi)

theorem isSupport : Support H.support := (Classical.choose_spec (support_of_body H.hc H.hi)).1

theorem reciprocity : ∀ᵐ y ∂σ, H.support (ω y) = (H.r y)⁻¹ := by
  filter_upwards [H.ray] with y hy
  exact (Classical.choose_spec (support_of_body H.hc H.hi)).2.2 _ _ hy.1 hy.2.1 hy.2.2

theorem feasible {e : E} (he : e ∈ H.body) : Feasible e H.support :=
  ⟨H.isSupport,(Classical.choose_spec (support_of_body H.hc H.hi)).2.1 _ he⟩

end Profile
end Planar.KY

