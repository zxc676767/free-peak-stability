import MTConvert
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.JI
open Dimension ND BL
variable {n : ℕ} {s a b c m k v : ℝ} {f g : Space n → ℝ}

variable (L : Space n ≃ₗ[ℝ] Space n) (z : Space n)

def move (x : Space n) := L x + z
def back (y : Space n) := L.symm (y-z)
def scale := |(LinearMap.det L.toLinearMap)⁻¹|
def imageDensity (f : Space n → ℝ) (y : Space n) := scale L * f (back L z y)

theorem scale_pos : 0 < scale L := by
  rw [scale,abs_pos,Ne,inv_eq_zero,← LinearEquiv.coe_det]
  exact Units.ne_zero _

theorem back_move (x : Space n) : back L z (move L z x) = x := by simp [back,move]

theorem move_back (x : Space n) : move L z (back L z x) = x := by simp [back,move]

theorem move_cont : Continuous (move L z) :=
  L.toLinearMap.continuous_of_finiteDimensional.add continuous_const

theorem back_cont : Continuous (back L z) :=
  L.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)

theorem back_mix (x y : Space n) (ha : a+b=1) :
    back L z (a • x+b • y) = a • back L z x+b • back L z y := by
  have he : a • x+b • y-z = a • (x-z)+b • (y-z) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,ha,one_smul]
  rw [back,he,map_add,map_smul,map_smul]
  rfl

theorem volume_move : (volume : Measure (Space n)).map (move L z) =
    ENNReal.ofReal (scale L) • volume := by
  have hd : LinearMap.det L.toLinearMap ≠ 0 := by rw [← LinearEquiv.coe_det];exact Units.ne_zero _
  rw [show move L z = (fun x => x+z) ∘ L.toLinearMap from rfl,
    ← Measure.map_map (show Measurable (fun x => x+z) from measurable_id.add measurable_const) L.toLinearMap.continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd,Measure.map_smul,map_add_right_eq_self]
  rfl

theorem transported (hf : Law s f) :
    MeasurePreserving (move L z) (sampling f) (sampling (imageDensity L z f)) := by
  have hm := (move_cont L z).measurable
  have hb := hf.usc.measurable.comp (back_cont L z).measurable
  have h : (sampling f).map (move L z) =
      (volume.map (move L z)).withDensity (fun y => ENNReal.ofReal (f (back L z y))) := by
    ext A hA
    rw [Measure.map_apply hm hA,sampling,withDensity_apply _ (hm hA),
      withDensity_apply _ hA,←lintegral_indicator (hm hA),←lintegral_indicator hA]
    erw [lintegral_map (hb.ennreal_ofReal.indicator hA) hm]
    apply lintegral_congr
    intro x
    simp [indicator,back_move]
  refine ⟨hm,?_⟩
  rw [h,volume_move,withDensity_smul_measure]
  erw [← withDensity_smul _ hb.ennreal_ofReal]
  unfold sampling
  congr 1
  ext y
  simp [imageDensity,ENNReal.ofReal_mul (scale_pos L).le]

end Planar.JI
