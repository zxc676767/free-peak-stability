import TCPos

/-! The reference mean absolute deviation controls the cut denominator near the mean. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

def dispersion (I : Set ℝ) (n : ℕ) (w l : ℝ → ℝ) :=
  ∫ t in I, |(l t-referenceMean I n w l) * (T I n w t*w t)|

namespace Model
variable (h : Model I n w l)
include h

theorem dispersion_pos : 0 < dispersion I n w l := by
  have he : ∃ x ∈ I, l x ≠ referenceMean I n w l := by
    obtain ⟨x,hx⟩ := h.dom.nonempty
    obtain ⟨y,hy,hxy⟩ := h.dom.lt hx
    by_cases he : l x = referenceMean I n w l
    · exact ⟨y,hy,he ▸ (h.ls hx hy hxy).ne'⟩
    exact ⟨x,hx,he⟩
  obtain ⟨x,hx,hx'⟩ := he
  refine positive_integral h.dom ?_ h.centered_int.abs (fun _ _ => abs_nonneg _) hx
    (abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr hx') (h.T_weight_pos hx).ne'))
  exact ((h.lc.sub continuousOn_const).mul ((T_cont I n w).continuousOn.mul h.wc)).abs

theorem dispersion_le (hz : z ∈ I) :
    dispersion I n w l ≤ 2*tailCost I n w l z + 2*|l z-referenceMean I n w l| := by
  let r := fun t => T I n w t * w t
  let B := referenceMean I n w l
  let q := fun t => (l t-B)*r t
  let δ := |l z-B|
  let g := fun t => 2*δ * r t
  have hg : IntegrableOn g I := h.T_int.integrable.const_mul _
  have hq : IntegrableOn q I := h.centered_int
  have hf : (∫ t in Iic z, |q t| ∂volume.restrict I) ≤
      (∫ t in Iic z, g t - q t ∂volume.restrict I) := by
    refine integral_mono_ae hq.integrable.abs.integrableOn
      (hg.integrable.sub hq.integrable).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic,
      ae_restrict_of_ae (ae_restrict_mem h.dom.isOpen.measurableSet)] with t ht ht'
    have hr : 0 ≤ r t := (h.T_weight_pos ht').le
    have he : q t ≤ δ*r t :=
      mul_le_mul_of_nonneg_right ((sub_le_sub_right (h.ls.monotoneOn ht' hz ht) B).trans
        (le_abs_self _)) hr
    have hδ : 0 ≤ δ*r t := mul_nonneg (abs_nonneg _) hr
    change |q t| ≤ g t - q t
    unfold g
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hf' : (∫ t in Ioi z, |q t| ∂volume.restrict I) ≤
      (∫ t in Ioi z, g t + q t ∂volume.restrict I) := by
    refine integral_mono_ae hq.integrable.abs.integrableOn
      (hg.integrable.add hq.integrable).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (ae_restrict_mem h.dom.isOpen.measurableSet)] with t ht ht'
    have hr : 0 ≤ r t := (h.T_weight_pos ht').le
    have he : -δ*r t ≤ q t :=
      mul_le_mul_of_nonneg_right ((neg_abs_le _).trans
        (sub_le_sub_right (h.ls hz ht' ht).le B)) hr
    have hδ : 0 ≤ δ*r t := mul_nonneg (abs_nonneg _) hr
    change |q t| ≤ g t + q t
    unfold g
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [integral_sub hg.integrable.integrableOn hq.integrable.integrableOn] at hf
  rw [integral_add hg.integrable.integrableOn hq.integrable.integrableOn] at hf'
  have hgg : (∫ t in I, g t) = 2*δ := by
    change (∫ t in I, 2*δ * r t) = _
    rw [integral_const_mul,show (∫ t in I, r t) = 1 from h.T_mass,mul_one]
  have hqq : (∫ t in I, q t) = 0 := h.centered_zero
  change (∫ t in I, |q t|) ≤ 2*(∫ t in Ioi z, q t ∂volume.restrict I) + 2*δ
  have he := add_le_add hf hf'
  rw [← cutsplit hq.abs z]
  linarith only [he,(cutsplit hq z).trans hqq,(cutsplit hg z).trans hgg]

end Model

end Planar.TF

