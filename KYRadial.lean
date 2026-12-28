import KYCertificate
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.KY
open Planar.JD Planar.JD.Product

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


/-- Uniform relative errors on a bounded L¹ family need no
equi-integrability assumption. -/
theorem small_relative {u v w : ℕ → Lp ℝ 1 μ} {x : Lp ℝ 1 μ} {B : ℝ}
    (hb : 0 < B) (hw : ∀ᶠ j in atTop, ‖w j‖ ≤ B)
    (hv : Tendsto v atTop (𝓝 x))
    (he : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ᵐ y ∂μ,
      |u j y-v j y| ≤ ε * |w j y|) :
    Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := (ε/2)/B
  have hp : 0 < η := by unfold η; positivity
  filter_upwards [hw,he η hp,Metric.tendsto_nhds.mp hv _ (half_pos hε)] with j hj hj' hv'
  have hdist : dist (u j) (v j) ≤ η * ‖w j‖ := by
    rw [dist_eq_norm,L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,← integral_const_mul]
    refine integral_mono_ae (L1.integrable_coeFn _).norm
      ((L1.integrable_coeFn _).norm.const_mul _) ?_
    filter_upwards [Lp.coeFn_sub (u j) (v j),hj'] with y hy hy'
    simpa only [hy,Pi.sub_apply,Real.norm_eq_abs] using hy'
  have h₀ := hdist.trans (mul_le_mul_of_nonneg_left hj hp.le)
  rw [show η * B = ε/2 from div_mul_cancel₀ _ hb.ne'] at h₀
  exact (dist_triangle _ (v j) _).trans_lt (by linarith only [h₀,hv'])

/-- The polar reciprocal multiplier has a uniform modulus even when
the radii have no first-order rate of convergence. -/
theorem ratio_modulus {r u v ε : ℝ} (hr : 0 < r) (he : 0 < ε) (hs : ε ≤ 1/2)
    (hu : |u-r| ≤ ε*r) (hv : |v-r| ≤ ε*r) :
    0 < u ∧ 0 < v ∧ |r^2/(u*v)-1| ≤ 10*ε := by
  have h := mul_le_mul_of_nonneg_right hs hr.le
  have hu' : r/2 ≤ u := by linarith only [h,(abs_le.mp hu).1]
  have hv' : r/2 ≤ v := by linarith only [h,(abs_le.mp hv).1]
  have hup := (half_pos hr).trans_le hu'
  have hvp := (half_pos hr).trans_le hv'
  have h₀ : r/2 * (r/2) ≤ u*v :=
    mul_le_mul hu' hv' (half_pos hr).le hup.le
  have h₁ : u ≤ 3*r/2 := by linarith only [h,(abs_le.mp hu).2]
  refine ⟨hup,hvp,?_⟩
  have hp := mul_pos hup hvp
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [show r^2-u*v=r*(r-u)+u*(r-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_pos hup,abs_sub_comm r u,abs_sub_comm r v]
  have hm := mul_le_mul h₁ hv (abs_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hu hr.le,hm,mul_le_mul_of_nonneg_left h₀ he.le]

theorem reciprocal_modulus {m r u ε : ℝ} (hm : 0 < m) (hr : m ≤ r) (he : 0 < ε)
    (hs : ε ≤ 1/2) (hu : |u-r| ≤ ε*m) :
    |u⁻¹-r⁻¹| ≤ 2*ε/m := by
  have hu' : m/2 ≤ u := by
    linarith only [hr,mul_le_mul_of_nonneg_right hs hm.le,(abs_le.mp hu).1]
  have hup := (half_pos hm).trans_le hu'
  have hp := hm.trans_le hr
  have h₀ := mul_le_mul hu' hr hm.le hup.le
  rw [show u⁻¹-r⁻¹ = (r-u)/(u*r) by field_simp,abs_div,abs_of_pos (mul_pos hup hp),
    abs_sub_comm,div_le_div_iff₀ (mul_pos hup hp) hm]
  linarith only [mul_le_mul_of_nonneg_right hu hm.le,mul_le_mul_of_nonneg_left h₀ he.le]

end Planar.KY

