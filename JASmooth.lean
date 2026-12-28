import JACLT
import JPRealize

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


open QC JP
variable {P R : Measure ℝ} [IsProbabilityMeasure P] {A L : ℝ}

def compare (R : Measure ℝ) (A c : ℝ) := ∫ y, Phi ((c-y)/Real.sqrt A) ∂R

theorem convolution_error (R : Measure ℝ) [IsProbabilityMeasure R] (hA : 1 ≤ A) (x c : ℝ) :
    |(plus R (center A)).real (Iic (c-x)) - compare R A c| ≤
    budget A + |x|/Real.sqrt A/TG.K := by
  let D := budget A + |x|/Real.sqrt A/TG.K
  let S := (fun z : ℝ × ℝ => z.1+z.2) ⁻¹' Iic (c-x)
  have hs : MeasurableSet S := (measurable_fst.add measurable_snd) measurableSet_Iic
  let F := fun y => Phi ((c-y)/Real.sqrt A)
  have hf : Integrable F R :=
    (integrable_const (1:ℝ)).mono'
      (QS.Phi_cont.measurable.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun _ => QE.norm_Phi _)
  have hh (y : ℝ) : |(center A).real (Prod.mk y ⁻¹' S) - F y| ≤ D := by
    have hA' : 0 < A := lt_of_lt_of_le zero_lt_one hA
    let t := (c-x-y)/Real.sqrt A
    have he : Prod.mk y ⁻¹' S = Iic (Real.sqrt A * t) := by
      rw [show Real.sqrt A * t = c-x-y from mul_div_cancel₀ _ (by positivity)]
      ext z
      simp [S,le_sub_iff_add_le',add_comm]
    rw [he]
    refine (abs_sub_le _ (Phi t) _).trans (add_le_add (real_error hA t) ?_)
    unfold F t
    apply (QE.phi_abs _ _).trans_eq
    rw [←sub_div,show c-x-y-(c-y) = -x by ring,abs_div,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hb := QE.conditional_error hs hf (integrable_const D) hh
  rw [integral_const,measureReal_univ_eq_one,one_smul] at hb
  rw [plus,map_measureReal_apply (measurable_fst.add measurable_snd) measurableSet_Iic]
  exact hb

theorem total_error (R : Measure ℝ) [IsProbabilityMeasure R]
    (hi : Integrable (fun t : ℝ => t^2) P)
    (hA : 1 ≤ A) (hL : 0 < L) (t : ℝ) :
    |(divide (plus P (plus R (center A))) (L^2)).real (Iic t) - compare R A (t*L)| ≤
      budget A + (∫ x, |x| ∂P)/Real.sqrt A/TG.K := by
  let S := (fun z : ℝ × ℝ => z.1+z.2) ⁻¹' Iic (t*L)
  have hs : MeasurableSet S := (measurable_fst.add measurable_snd) measurableSet_Iic
  have h (x : ℝ) : |(plus R (center A)).real (Prod.mk x ⁻¹' S) - compare R A (t*L)| ≤
      budget A + |x|/Real.sqrt A/TG.K := by
    have he : Prod.mk x ⁻¹' S = Iic (t*L-x) := by ext y;simp [S,le_sub_iff_add_le']
    rw [he]
    exact convolution_error R hA x _
  have hy := ((CX.unlift_first measurable_id hi).abs.div_const (Real.sqrt A)).div_const TG.K
  have hb := QE.conditional_error hs (integrable_const _)
    ((integrable_const _).add hy) h
  erw [integral_const,measureReal_univ_eq_one,one_smul,integral_add (integrable_const _) hy,
    integral_const,measureReal_univ_eq_one,one_smul,integral_div,integral_div] at hb
  have he : (fun x => x / Real.sqrt (L^2)) ⁻¹' Iic t = Iic (t*L) := by
    ext y;simp [Real.sqrt_sq hL.le,div_le_iff₀ hL]
  rw [divide,map_measureReal_apply (by fun_prop) measurableSet_Iic,he,plus,
    map_measureReal_apply (measurable_fst.add measurable_snd) measurableSet_Iic]
  exact hb

end Planar.JA
