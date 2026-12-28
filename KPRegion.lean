import KPMoving

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ t c r : ℝ}

namespace Prism

theorem slab_limit (i : Face) (c : ℝ) (ht : 0<t) (hi : i.1=true → t=1) :
    Tendsto (fun δ => volume.real (slab i (t+c*δ) δ)/(2*δ)) (𝓝[>] 0)
      (𝓝 (weight i*t^2)) := by
  have h := (varying i c 1 ht hi).sub (varying i c (-1) ht hi)
  rw [← sub_mul,flux_delta] at h
  have hd := h.tendsto_slope_zero_right
  simp only [zero_add,mul_zero,add_zero,sub_self,sub_zero,smul_eq_mul,← div_eq_inv_mul] at hd
  have hh := hd.div_const 2
  rw [show (1-(-1:ℝ))*weight i*t^2/2=weight i*t^2 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [slab_volume _ _ (show 0<δ from hδ).le,one_mul,neg_mul,one_mul]
  ring

theorem slab_mono (i : Face) (δ : ℝ) {s t : ℝ} (h : s ≤ t) :
    slab i s δ ⊆ slab i t δ := by
  intro x hx
  refine ⟨hx.1,hx.2.1,fun j hj => (hx.2.2 j hj).trans ?_⟩
  split <;> first | exact h | rfl

end Prism

/-- Exact first-order areas, including the lower-face radial truncation. -/
theorem region_limit (i : Face) (hα : 0<α) (hα1 : α<1) :
    Tendsto (fun δ => volume.real (region i α δ)/(2*δ)) (𝓝[>] 0)
      (𝓝 (weight i * factor i α)) := by
  have h := Prism.slab_limit i (-12) zero_lt_one (fun _ => rfl)
  simp only [one_pow,mul_one,neg_mul,← sub_eq_add_neg] at h
  by_cases hi : i.1=true
  · simpa [region,hi,factor] using h
  have hl := Prism.slab_limit i 0 hα (fun h => (hi h).elim)
  simp only [zero_mul,add_zero] at hl
  have hδ := h.sub hl
  rw [show weight i - weight i*α^2 = weight i * factor i α by
    rw [factor,if_neg hi,mul_sub,mul_one]] at hδ
  refine hδ.congr' ?_
  have ha : 0<(1-α)/12 := by linarith
  filter_upwards [Ioo_mem_nhdsGT ha] with δ hδ
  have he : α ≤ 1-12*δ := by linarith only [hδ.2]
  rw [region,if_neg hi,measureReal_diff (Prism.slab_mono i δ he)
    (Prism.slab_meas _ _ _) (Prism.slab_fin _ _ _),sub_div]

end Planar.JW.Patch
