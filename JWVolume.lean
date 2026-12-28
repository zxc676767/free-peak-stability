import JWBase
import JWPrim

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
theorem xyz (hu : 0 ≤ u) (hz : z ∈ Icc 0 w) (y : ℝ) :
    (∫ x : ℝ, (region u v w).indicator (1 : ℝ × ℝ × ℝ → ℝ) (z,y,x)) =
      (Icc 0 (v+b*z)).indicator (fun y => u+a*z+k*y) y := by
  by_cases hy : y ∈ Icc 0 (v+b*z)
  · have he : (fun x : ℝ => (region u v w).indicator (1 : ℝ × ℝ × ℝ → ℝ) (z,y,x)) =
        (Icc 0 (u+a*z+k*y)).indicator (1 : ℝ → ℝ) := by
      ext x
      simp [Set.indicator,region,hz,hy,-mem_Icc]
    have hn := add_nonneg (add_nonneg hu (mul_nonneg (show 0 ≤ a by norm_num [a]) hz.1))
      (mul_nonneg (show 0 ≤ k by norm_num [k]) hy.1)
    rw [he,integral_indicator_one measurableSet_Icc,Real.volume_real_Icc,sub_zero,max_eq_left hn,
      indicator_of_mem hy]
  · simp [indicator,region,hy,-mem_Icc]

theorem yz (hu : 0 ≤ u) (hv : 0 ≤ v+b*w) (z : ℝ) :
    (∫ y : ℝ, ∫ x : ℝ, (region u v w).indicator (1 : ℝ × ℝ × ℝ → ℝ) (z,y,x)) =
      (Icc 0 w).indicator (area u v) z := by
  by_cases hz : z ∈ Icc 0 w
  · simp_rw [xyz hu hz]
    have hl : 0 ≤ v+b*z := hv.trans
      (add_le_add le_rfl (mul_le_mul_of_nonpos_left hz.2 (by norm_num [b])))
    rw [integral_indicator measurableSet_Icc,indicator_of_mem hz,inner_integral u v z hl]
  · simp [indicator,region,hz,-mem_Icc]

theorem cut_volume (hu : 0 ≤ u) (hv : 0 ≤ v+b*w) (hw : 0 ≤ w) :
    volume.real (cut u v w) = cubic u v w := by
  have hm : MeasurableSet (region u v w) := by
    rw [region_image]
    exact splitE.measurableSet_image.mpr (closed ..).measurableSet
  have hf : volume (region u v w) ≠ ∞ := by
    rw [region_image,← split_mp.measure_preimage (s:=splitE '' cut u v w)
      ((splitE.measurableSet_image.mpr (closed ..).measurableSet).nullMeasurableSet),
      preimage_image_eq _ splitE.injective]
    exact (compact ..).measure_lt_top.ne
  let g := (region u v w).indicator (1 : ℝ × ℝ × ℝ → ℝ)
  have hi : Integrable g (volume.prod (volume.prod volume)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const.mpr (Or.inr hf.lt_top))
  rw [region_volume,← integral_indicator_one hm]
  change (∫ q, g q ∂volume.prod (volume.prod volume)) = _
  rw [integral_prod _ hi,← outer_integral u v hw,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with z hz
  rw [integral_prod _ hz]
  exact yz hu hv z
end Planar.JW
