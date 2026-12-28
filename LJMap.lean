import LJBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}
variable {S : Base n} {F G W H D : Space n → ℝ}
theorem map_left (ht : t ∈ KD.I) (hs : t < 1) :
    (π₂ S).map (blend t) ≤ ENNReal.ofReal (((1-t)^n)⁻¹) • μ S := by
  rw [Measure.le_iff]
  intro T hS
  rw [Measure.map_apply (blend_measurable _) hS,π₂,
    Measure.prod_apply_symm ((blend_measurable t) hS),Measure.smul_apply,smul_eq_mul]
  have ht' : (∫⁻ _ : Space n, ENNReal.ofReal (((1-t)^n)⁻¹) * μ S T ∂μ S) =
      ENNReal.ofReal (((1-t)^n)⁻¹) * μ S T := by simp
  refine (lintegral_mono_ae ?_).trans_eq ht'
  filter_upwards [on_base S] with y hy
  exact section_bound ht hs hy hS

theorem map_right (ht : t ∈ KD.I) (hs : 0 < t) :
    (π₂ S).map (blend t) ≤ ENNReal.ofReal ((t^n)⁻¹) • μ S := by
  have h := map_left (S:=S) (t:=1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    (sub_lt_self _ hs)
  rwa [map_swap,sub_sub_cancel] at h

theorem map_bound (ht : t ∈ KD.I) :
    (π₂ S).map (blend t) ≤ ENNReal.ofReal (((max t (1-t))^n)⁻¹) • μ S := by
  rcases le_total t (1-t) with h|h
  · rw [max_eq_right h]
    exact map_left ht (by linarith)
  · rw [max_eq_left h]
    exact map_right ht (by linarith)

end Planar.LJ
