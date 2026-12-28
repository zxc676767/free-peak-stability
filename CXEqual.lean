import CXSigned
/-! When the means already coincide, the monotone quotient forces the
two densities of the lifts to coincide. The quotient then holds pointwise. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.CX
open Ref
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}
variable {n : ℕ} {s c d : ℝ} {F : ℝ → ℝ}

theorem Match.equal_ae (h : Match μ X ν Y F n s c) (hi : Integrable X μ)
    (hj : Integrable Y ν) (he : (∫ x,X x ∂μ) = ∫ y,Y y ∂ν) : p μ X =ᵐ[volume] p ν Y := by
  let D := fun t => if t = (0:ℝ) then (0:ℝ) else p μ X t - p ν Y t
  have hd : D =ᵐ[volume] (fun t => p μ X t - p ν Y t) := by
    filter_upwards [ae_ne_real 0] with t ht
    exact if_neg ht
  have hb := (balanced h.ym h.xm hj hi he.symm).replace hd
  have hz (t : ℝ) (ht : t ≤ 0) : D t = 0 := by
    rcases ht.eq_or_lt with e|e
    · simp [D,e]
    · simp [D,e.ne,p_zero h.xn e,p_zero h.yn e]
  have hsg (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hx' : D x < 0) : D y ≤ 0 := by
    rw [show D x = p μ X x - p ν Y x from if_neg hx.ne',sub_neg] at hx'
    rw [show D y = p μ X y - p ν Y y from if_neg (hx.trans hxy).ne',sub_nonpos]
    apply (mul_le_mul_iff_of_pos_right (h.positive x hx)).mp
    exact (h.ratio hx hxy).trans (by
      rw [mul_comm (p ν Y y)]
      exact mul_le_mul_of_nonneg_right hx'.le (p_nonneg _ _ _))
  let S := {t : ℝ | D t < 0}
  have hp (t : ℝ) (ht : t ∈ S) : 0 < t :=
    lt_of_not_ge (fun ht' => (ne_of_lt ht) (hz t ht'))
  have hl : BddBelow S := ⟨0,fun t ht => (hp t ht).le⟩
  have hi' : D =ᵐ[volume] 0 := by
    by_cases hn : S.Nonempty
    · apply hb.one_crossing (a:=sInf S)
      · intro t ht
        exact not_lt.mp fun hn' => not_le.mpr ht (csInf_le hl (show t ∈ S from hn'))
      · intro t ht
        obtain ⟨x,hx,hxt⟩ := exists_lt_of_csInf_lt hn ht
        exact hsg x t (hp x hx) hxt hx
    · exact (integral_eq_zero_iff_of_nonneg (fun t => not_lt.mp fun ht =>
        hn ⟨t,ht⟩) hb.int).mp hb.mass
  filter_upwards [hd.symm.trans hi'] with t ht
  exact sub_eq_zero.mp ht

theorem inside_eq {f g : ℝ → ℝ} (he : f =ᵐ[volume] g) {u v : ℝ} (hu : u < v) :
    ∃ x ∈ Ioo u v, f x = g x := by
  by_contra hn
  have h : 0 < volume (Ioo u v) := by simp [Real.volume_Ioo,hu]
  exact h.ne' (measure_mono_null (fun x hx he' => hn ⟨x,hx,he'⟩) (ae_iff.mp he))


omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Match.equal_pos (h : Match μ X ν Y F n s c) (he : p μ X =ᵐ[volume] p ν Y)
    (t : ℝ) (ht : 0 < t) : p μ X t = p ν Y t := by
  obtain ⟨x,hx,ex⟩ := inside_eq he ht
  obtain ⟨y,hy,ey⟩ := inside_eq he (show t < t+1 by linarith)
  have h1 := h.ratio hx.1 hx.2
  have h2 := h.ratio ht hy.1
  rw [ex,mul_comm (p ν Y x)] at h1
  rw [ey,mul_comm (p ν Y y)] at h2
  exact le_antisymm (le_of_mul_le_mul_right h1 (h.positive _ hx.1))
    (le_of_mul_le_mul_right h2 (h.positive _ (ht.trans hy.1)))

theorem Match.eq_iff (h : Match μ X ν Y F n s c) (hi : Integrable X μ)
    (hj : Integrable Y ν) : (∫ x,X x ∂μ) = (∫ y,Y y ∂ν) ↔
    ∀ t > 0, tilt μ X t = tilt ν Y t := by
  constructor
  · intro he t ht
    exact mul_left_cancel₀ (Real.exp_pos (-t)).ne' (h.equal_pos (h.equal_ae hi hj he) t ht)
  · intro he
    suffices hp : (∫ x,X x ∂μ)+1 = (∫ y,Y y ∂ν)+1 from add_right_cancel hp
    rw [← p_mean h.xm hi,← p_mean h.ym hj]
    apply integral_congr_ae
    filter_upwards [ae_ne_real 0] with t ht
    rcases lt_or_gt_of_ne ht with e|e
    · rw [p_zero h.xn e,p_zero h.yn e]
    · simp only [p,he t e]

end Planar.CX
