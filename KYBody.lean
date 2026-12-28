import KYRadial
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.KY
open Planar.JD Planar.JD.Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


def bodyPolar (K : Set E) := {z : E →L[ℝ] ℝ | ∀ x ∈ K, z x ≤ 1}

theorem bodyPolar_compact [FiniteDimensional ℝ E] {K : Set E} (hi : 0 ∈ interior K) :
    IsCompact (bodyPolar K) := by
  have hc : IsClosed (bodyPolar K) := by
    have he : bodyPolar K = ⋂ x ∈ K, {z : E →L[ℝ] ℝ | z x ≤ 1} := by
      ext z
      simp [bodyPolar]
    rw [he]
    exact isClosed_biInter fun x _ => isClosed_le
      (ContinuousLinearMap.apply ℝ ℝ x).continuous continuous_const
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hi)
  refine (isCompact_closedBall (0:E →L[ℝ] ℝ) r⁻¹).of_isClosed_subset hc ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (inv_nonneg.mpr hr.le)
  intro x hx
  have h₁ : r • x ∈ K :=
    hb (by simp [Metric.mem_closedBall,norm_smul,hx,abs_of_pos hr])
  have h₂ : -(r • x) ∈ K :=
    hb (by simp [Metric.mem_closedBall,norm_smul,hx,abs_of_pos hr])
  have h₃ := hz _ h₁
  have h₄ := hz _ h₂
  simp only [map_neg,map_smul,smul_eq_mul] at h₃ h₄
  rw [Real.norm_eq_abs,← one_div,le_div_iff₀ hr,mul_comm,← abs_of_pos hr,
    ← abs_mul]
  exact abs_le'.mpr ⟨h₃,h₄⟩

theorem bodyPolar_convex (K : Set E) : Convex ℝ (bodyPolar K) := by
  intro x hx y hy a b ha hb hab z hz
  change a*x z + b*y z ≤ 1
  exact (add_le_add (mul_le_of_le_one_right ha (hx _ hz))
    (mul_le_of_le_one_right hb (hy _ hz))).trans_eq hab

/-- Supporting hyperplane normalized at an arbitrary boundary point,
with the body recentered at an interior point. -/
theorem touch {K : Set E} (hc : Convex ℝ K) (hi : 0 ∈ interior K) {x : E}
    (hx : x ∉ interior K) : ∃ z ∈ bodyPolar K, z x = 1 ∧ ∀ w ∈ K, z w ≤ 1 := by
  obtain ⟨g,hg⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hx
  have hp : 0 < g x := by simpa using hg 0 hi
  have hs : interior K ⊆ {y | g y ≤ g x} := fun y hy => (hg y hy).le
  have h := closure_minimal hs (isClosed_le g.continuous continuous_const)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior ⟨0,hi⟩] at h
  have hz : (g x)⁻¹ • g ∈ bodyPolar K := by
    intro y hy
    change (g x)⁻¹ * g y ≤ 1
    rw [← div_eq_inv_mul,div_le_iff₀ hp,one_mul]
    exact h (subset_closure hy)
  exact ⟨_,hz,inv_mul_cancel₀ hp.ne',hz⟩

/-- Genuine convex bodies give feasible support functions. In recentered
coordinates the constraint 0 ∈ G of HPEquality reads -p₀ ∈ G-p₀. -/
theorem support_of_body [FiniteDimensional ℝ E] {K : Set E}
    (hc : Convex ℝ K) (hi : 0 ∈ interior K) :
    ∃ f : C(E,ℝ), Support f ∧ (∀ e ∈ K, f e ≤ 1) ∧
      ∀ x : E, ∀ r : ℝ, 0 < r → r • x ∈ K → r • x ∉ interior K → f x = r⁻¹ := by
  have hz : (0 : E →L[ℝ] ℝ) ∈ bodyPolar K := fun _ _ => zero_le_one
  obtain ⟨f,hf⟩ := maximum_continuous (bodyPolar_compact hi) ⟨0,hz⟩
  refine ⟨f,⟨_,bodyPolar_compact hi,bodyPolar_convex K,hf⟩,?_,?_⟩
  · intro e he
    obtain ⟨z,hz',h⟩ := (hf e).1
    exact h ▸ hz' e he
  · intro x r hr hx hx'
    obtain ⟨z,hz',h⟩ := (hf x).1
    obtain ⟨w,hw,hw',_⟩ := touch hc hi hx'
    have he := (hf x).2 w hw
    have hle := hz' _ hx
    rw [map_smul,smul_eq_mul,h] at hle
    rw [map_smul,smul_eq_mul] at hw'
    apply mul_left_cancel₀ hr.ne'
    rw [mul_inv_cancel₀ hr.ne']
    exact le_antisymm hle (hw' ▸ mul_le_mul_of_nonneg_left he hr.le)

end Planar.KY

