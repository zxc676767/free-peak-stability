import KDFrame
import KDLoss
import KGCompare

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
open KG KA
variable {A B : Set E}
variable (S : KG.Profile A) (T : KG.Profile B) (R : KG.Profile (middle A B))

theorem both_controls :
    Control (upDiff S T) (Dens S T R) (size R (midScale S T)) (theta S T) ∧
    Control (lowDiff S T) (Dens S T R) (size R (midScale S T)) (theta S T) := by
  have h := profile_above S T R
  have g := profile_below S T R
  have hu := top_curve R (mid_pos S T).le
  have hv := bottom_curve R (mid_pos S T).le
  refine ⟨h.control g (theta_mem S T) hu hv,?_⟩
  have he := g.control h (theta_mem S T) hv hu
  rw [loss_symm] at he
  simp_rw [add_comm (lower R (midScale S T) _) (upper R (midScale S T) _)] at he
  exact he

include R in
theorem pair_bound (ha : volume.real A = 1) (hb : volume.real B = 1)
    {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1/16)
    (hc : volume.real (middle A B) ≤ 1+δ) :
    |(dilation S T)^2-1| ≤ 100*Real.sqrt δ ∧
    dev (upDiff S T) + dev (lowDiff S T) + |(dilation S T)^2-1| ≤ 5000*Real.sqrt δ := by
  obtain ⟨hu,hv⟩ := both_controls S T R
  have h0 : 0 ≤ ∫ x, Dens S T R x ∂μ := integral_nonneg_of_ae (unit_nn hu.defect)
  rw [dens_mean S T R ha hb] at h0
  have hc' : (∫ x, size R (midScale S T) x ∂μ) ≤ 4*(1-theta S T)^2*(1+δ) := by
    rw [int_middle]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := numbers (dpos S T) (theta_dil S T) hδ hs (sub_nonneg.mp h0) hc'
  rw [← dens_mean S T R ha hb] at h₃
  have hi := int_size R (midScale S T)
  have hj := size_nn R (mid_pos S T).le
  have h₅ := hu.oscillation (int_upDiff S T) (dens_int S T R) hi hj hδ hs h₁ h₂ h₃
  have h₆ := hv.oscillation (int_lowDiff S T) (dens_int S T R) hi hj hδ hs h₁ h₂ h₃
  exact ⟨h₄, by linarith only [h₄,h₅,h₆,Real.sqrt_nonneg δ]⟩
end Planar.KD
