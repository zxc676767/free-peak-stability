import Z8AWeight
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8A
open ND Dimension JA CX
set_option maxHeartbeats 1000000
variable {n : ℕ} {f : Space n → ℝ} {a b c d t y u : ℝ}


variable {α x z : ℝ}

theorem wd_cmp (h : Law 0 f) (hv : 0 < BL.variance f)
    (hp : 0 < α) (hp' : α ≤ Real.sqrt (BL.variance f))
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (he : a*x+b*y=z) (u v : QP.Vec n) :
    wd f α x u ^ a * wd f α y v ^ b ≤ wd f α z (a • u+b • v) := by
  let e := (JZ.coords n).symm
  let H := fun t => t * Real.sqrt (BL.variance f) + BL.mean f
  have hn := (wd_box h hv hp z).nn (a • u+b • v)
  by_cases hx : e u ∈ level f (H x)
  · by_cases hy : e v ∈ level f (H y)
    · have hz : e (a • u+b • v) ∈ level f (H z) := h.level_mix ha.le hb.le hab
        (by simp [Ref.T,H];linear_combination (Real.sqrt (BL.variance f))*he + BL.mean f * hab) _ hx _ hy
      change (level f (H x)).indicator (wt f α) (e u) ^ a * (level f (H y)).indicator (wt f α) (e v) ^ b ≤
        (level f (H z)).indicator (wt f α) (e (a • u+b • v))
      rw [indicator_of_mem hx,indicator_of_mem hy,indicator_of_mem hz]
      have h₁ : 0 < f (e u) := (h.level_iff.mp hx).1
      have h₂ : 0 < f (e v) := (h.level_iff.mp hy).1
      have h₃ : 0 < f (e (a • u+b • v)) := (h.level_iff.mp hz).1
      have hl : a*Real.log (f (e u)) + b*Real.log (f (e v)) ≤
          Real.log (f (e (a • u+b • v))) :=
        (h.shape.2.1 rfl).2 h₁ h₂ ha.le hb.le hab
      have hh := mul_le_mul_of_nonneg_left hl
        (sub_nonneg.mpr ((div_le_one (Real.sqrt_pos.mpr hv)).mpr hp'))
      have hw (w : Space n) (hw' : 0 < f w) : 0 < wt f α w := mul_pos hw' (Real.exp_pos _)
      rw [Real.rpow_def_of_pos (hw _ h₁),Real.rpow_def_of_pos (hw _ h₂),← Real.exp_add,
        ← Real.exp_log (hw _ h₃),Real.exp_le_exp,log_wt h α _ h₁,log_wt h α _ h₂,log_wt h α _ h₃]
      linear_combination hh + (α/Real.sqrt (BL.variance f))*(Real.log (M f)-BL.mean f)*hab
    · rw [show wd f α y v = 0 from indicator_of_not_mem hy _,Real.zero_rpow hb.ne',mul_zero]
      exact hn
  · rw [show wd f α x u = 0 from indicator_of_not_mem hx _,Real.zero_rpow ha.ne',zero_mul]
    exact hn

def tiltCDF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (α t : ℝ) :=
  tilt μ (fun x => α*X x) (α*t)

theorem mix_weighted (h : Law 0 f) (hv : 0 < BL.variance f)
    (hp : 0 < α) (hp' : α ≤ Real.sqrt (BL.variance f)) (he : (x+y)/2=z) :
    tiltCDF (sampling f) (QC.standardized f) α x *
    tiltCDF (sampling f) (QC.standardized f) α y ≤
      tiltCDF (sampling f) (QC.standardized f) α z ^ 2 := by
  unfold tiltCDF
  rw [wd_mass h hv hp,wd_mass h hv hp,wd_mass h hv hp]
  have hl := PL.tensor (fun h k hk => PL.prekopa h k hk)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
      (wd_box h hv hp x) (wd_box h hv hp y) (wd_box h hv hp z)
      (wd_cmp h hv hp hp' (by norm_num) (by norm_num) (by norm_num) (by linarith))
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hl
  have hh := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hl 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg (wd_box h hv hp x).nn),
    Real.sq_sqrt (integral_nonneg (wd_box h hv hp y).nn)] at hh
  exact hh

end Planar.Z8A