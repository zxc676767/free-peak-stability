import OBShift
import OBRadial
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {s x t : ℝ}

theorem Z_median (hs : 0<1+2*s) :
    (∫ x in {x | Z s x < 1}, Z s x ∂ν s) ≤ 1/2 := by
  obtain ⟨t,ht,hz,he,hl⟩ := Median.cutoff hs
  rw [← Median.value hs hz he] at hl
  have hh : (∫ x in Ioi t, Z s x ∂ν s) = ∫ x, pdf s (t+x)*Z s (t+x) ∂pos := by
    rw [← integral_indicator measurableSet_Ioi,ν_integral]
    unfold pos JW.pos
    rw [← integral_indicator measurableSet_Ioi,← integral_add_left_eq_self _ t,
      ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : 0<x
    · simp [indicator,h,ht.trans (lt_add_of_pos_right t h)]
    simp [indicator,h]
  rw [← hh] at hl
  apply le_trans (b:=∫ x in (Ioi t)ᶜ, Z s x ∂ν s)
  · apply setIntegral_mono_set (Z_int hs).integrableOn
      (ae_restrict_of_ae ((Z_pos hs).mono (fun x h => h.le)))
    apply Eventually.of_forall
    intro x hx h
    have hy : Z s t ≤ Z s x := mul_le_mul_of_nonneg_left
      ((T_strict s).monotone (show t≤x from le_of_lt h)) (by positivity)
    exact not_lt_of_ge (hz ▸ hy : 1 ≤ Z s x) hx
  linarith only [hl,integral_add_compl measurableSet_Ioi (Z_int hs) (s:=Ioi t),Z_mass hs]

end Planar.LB
