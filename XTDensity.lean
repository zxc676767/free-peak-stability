import XUHeight

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XT
open Dimension ND NP NJ OQ OR HG BL Ref OX XU
variable {n : ℕ} {s : ℝ}

theorem rate_conversion {R A : ℝ} {u v k : ℕ → ℝ} (hR : 0<R)
    (hk : Tendsto k atTop (𝓝 (1/R))) (he : ∀ᶠ j in atTop, v j=2*u j/k j) :
    Tendsto u atTop (𝓝 (A/(2*R))) ↔ Tendsto v atTop (𝓝 A) := by
  have hp := one_div_pos.mpr hR
  constructor
  · intro h
    have hl := (h.const_mul 2).div hk hp.ne'
    rw [show 2*(A/(2*R))/(1/R)=A by field_simp; ring] at hl
    exact hl.congr' (he.mono fun _ hj => hj.symm)
  intro h
  have hl := (h.mul hk).div_const 2
  rw [show A*(1/R)/2=A/(2*R) by ring] at hl
  refine hl.congr' ?_
  filter_upwards [he,hk.eventually_const_lt hp] with j hj hj'
  rw [hj,div_mul_cancel₀ _ hj'.ne',mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]

theorem best_nn {K : Set (Space n)} (hk : PR.Solid K) (hz : 0∈interior K)
    (F : Dir n → ℝ) : 0≤QC.best K F := by
  unfold QC.best
  refine le_csInf ⟨_,0,0,rfl⟩ ?_
  rintro _ ⟨b,x,rfl⟩
  exact integral_nonneg fun ω => mul_nonneg (pow_nonneg
    (OP.ray hk hz (OP.dir_nz ω)).1.le _) (abs_nonneg _)

theorem density_identity {f g : Space n → ℝ} (hf : Law s f) (hg : Law s g) (d : ℝ) :
    (∫ y, density f g d y) = 2*(BL.tv f g/d)/M f := by
  unfold density
  rw [integral_div,(HI.height_tv hf.M_eq.1 hf hg).2]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Planar.XT
