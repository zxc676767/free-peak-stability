import LPSurface

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

open Dimension KL.Plane
variable {K P J B T : Set (Space 2)} {R p k g : ℝ}
namespace Data
variable (M : Data μ) {w : Ω → ℝ} {e : E ≃L[ℝ] Space 2}

/-- On the zero-support normals the complementary summand must itself have
zero support. No stronger multiplier bound on those normals is needed. -/
theorem contact (hK : LH.Body K) (hJ : LH.Body J) (hj : 0∈J)
    (hr : 0 ≤ R) (hjK : J ⊆ R • K) (hs : M.surface e K)
    (h : Weight μ w R) (hp : M.test e w P) {t : ℝ}
    (hc : ∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' K) ω → w ω ≤ t) :
    Plane.mixed J P ≤ t*Plane.mixed J K := by
  have he : (e ⁻¹' J) ⊆ R • (e ⁻¹' K) := by
    rw [← Plane.pre_smul]
    exact Set.preimage_mono hjK
  have hz : (0:E)∈e ⁻¹' J := by simpa using hj
  have ht : ∀ᵐ ω ∂μ, w ω * M.obs (e ⁻¹' J) ω ≤ t * M.obs (e ⁻¹' J) ω := by
    filter_upwards [M.ae_goods,hc] with ω hg hh
    have hn := M.nonneg (hJ.pre e) hz hg
    by_cases ha : 0 < M.obs (e ⁻¹' K) ω
    · exact mul_le_mul_of_nonneg_right (hh ha) hn
    have hb := (M.inclusion (hJ.pre e) (hK.pre e) hr he hg).trans
      (mul_nonpos_of_nonneg_of_nonpos hr (not_lt.mp ha))
    simp only [le_antisymm hb hn,mul_zero,le_rfl]
  have hi := M.int (hJ.pre e)
  have hu := integral_mono_ae (h.int hi) (hi.const_mul t) ht
  rw [integral_const_mul,← hp _ hJ,← hs.2 _ hJ] at hu
  linarith only [hu]

/-- Construct both tests and prove all the geometric constraints for the
sharp planar dual bound. The contact restriction applies only at positive support. -/
theorem dual (hK : LH.Body K) (hv : volume.real K = 1)
    (hz : (0:Space 2)∈K) (he : MeasurePreserving e volume volume)
    (hs : M.surface e K) (hr : 0 < p+g) (h : Weight μ w (p+g)) (hb : M.balanced w)
    (hm : (∫ ω, w ω * M.obs (e ⁻¹' K) ω ∂μ) = 2*p)
    (hc : ∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' K) ω → w ω ≤ p+k) :
    ∃ P J, LH.Body P ∧ LH.Body J ∧ 0∈P ∧ 0∈J ∧ M.test e w P ∧
      Plane.mixed K P=p ∧ P+J=(p+g) • K ∧ Plane.mixed J P≤(p+k)*Plane.mixed J K := by
  obtain ⟨P,J,hP,hJ,hp,hj,hsum,hq⟩ := M.realize_split hK hv hz he hs hr h hb
  refine ⟨P,J,hP,hJ,hp,hj,hq,?_,hsum,?_⟩
  · linarith only [hq _ hK,hm]
  apply M.contact hK hJ hj hr.le _ hs h hq hc
  rw [← hsum]
  intro x hx
  exact ⟨0,hp,x,hx,zero_add _⟩
end Data

end Planar.LP
