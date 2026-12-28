import JAAdd
import JAResult
import JAGamma
import QSScale

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


open QC

theorem shift (hn : 0 < n) (t x : ℝ) :
    |(center n).real (Iic (Real.sqrt (n:ℝ)*t-x)) - Phi t| ≤
      QG.constant/Real.sqrt (n:ℝ) + |x|/Real.sqrt (n:ℝ)/TG.K := by
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  let s := (Real.sqrt (n:ℝ)*t-x)/Real.sqrt (n:ℝ)
  have h := nat_error hn s
  rw [show Real.sqrt (n:ℝ) * s = Real.sqrt (n:ℝ)*t-x from mul_div_cancel₀ _ hp.ne'] at h
  apply (abs_sub_le _ (Phi s) _).trans
  apply add_le_add h
  apply (QE.phi_abs _ _).trans_eq
  rw [show s-t = -x/Real.sqrt (n:ℝ) by unfold s;field_simp,abs_div,abs_neg,abs_of_pos hp]

theorem split_error (hn : 0 < n) (ha : a ∈ Icc (0:ℝ) 1) (t : ℝ) :
    |(center (a+n)).real (Iic (Real.sqrt (n:ℝ)*t)) - Phi t| ≤
      QG.constant/Real.sqrt (n:ℝ) + 1/Real.sqrt (n:ℝ)/TG.K := by
  let S := {z : ℝ × ℝ | z.1+z.2 ≤ Real.sqrt (n:ℝ)*t}
  have hS : MeasurableSet S := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have m := center_moments ha.1
  have h' (x : ℝ) : |(center n).real (Prod.mk x ⁻¹' S) - Phi t| ≤
      QG.constant/Real.sqrt (n:ℝ) + |x|/Real.sqrt (n:ℝ)/TG.K := by
    have he : Prod.mk x ⁻¹' S = Iic (Real.sqrt (n:ℝ)*t-x) := by
      ext y; simp [S,le_sub_iff_add_le',add_comm x]
    rw [he]
    exact shift hn t x
  have hi := (m.one.abs.div_const (Real.sqrt (n:ℝ))).div_const TG.K
  have hm := center_add ha.1 (Nat.cast_nonneg (α:=ℝ) n)
  have hh := QE.conditional_error hS (integrable_const (Phi t) (μ:=center a))
    ((integrable_const _).add hi) h'
  erw [integral_const,measureReal_univ_eq_one,one_smul,
    integral_add (integrable_const _) hi,integral_const,
    measureReal_univ_eq_one,one_smul,integral_div,integral_div] at hh
  rw [←hm.map_eq,map_measureReal_apply hm.measurable measurableSet_Iic]
  refine hh.trans (add_le_add le_rfl ?_)
  apply div_le_div_of_nonneg_right _ TG.K_pos.le
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hs := QE.first_bound m.two
  rw [m.variance] at hs
  nlinarith [ha.2]

end Planar.JA
