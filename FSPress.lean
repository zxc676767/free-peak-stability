import FSPressClip
import FSPressScale

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension V.Free FL
variable {s c δ E t R d : ℝ} {f g G h : Space 1 → ℝ}

theorem pressure_lower (hs : 0 < 1+s) (hf : Law s f) (hg : Law s g)
    (hp : BL.ProfileOf g (BP.high s c)) (hm : M g = M f) (hc : 0 ≤ c)
    (hc' : 0 < c → c ∈ BP.interval (-s)) (hd : 0 < δ)
    (ht : BL.tv f g + V.Free.lost 1 s c ≤ E) (he : FL.factor 1 s * E ≤ 1/2) :
    FL.pressure g (M f * Real.exp (-δ)) - FL.pressure f (M f * Real.exp (-δ)) +
    V.Free.lost 1 s c * (1-FL.pressure g (M f * Real.exp (-δ))) -
    2 * FL.factor 1 s * E * V.ref 1 s (BP.time (-s) c+δ) ≤ FP.dist s f := by
  have hs' := one hs
  obtain ⟨G,ha,hr,htm⟩ := cap_extension hs hg hp hc hc'
  have hδ := add_pos_of_nonneg_of_pos htm hd
  have h₀ := (mul_pos hf.M_eq.1 (Real.exp_pos (-δ))).le
  have h₁ : M f * Real.exp (-δ) ≤ M g := by
    rw [hm]
    exact mul_le_of_le_one_right hf.M_eq.1.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.le))
  have h₂ := ref_pos hs' hδ
  refine FP.lower hf one_pos hs' ?_
  intro h hh hv
  rcases le_total (BL.tv f h) E with hu|hu
  · have h₃ := support hh one_pos hs' hv hδ h₀
    rw [← pressure_eq ha.law one_pos hs' ha.mean hδ] at h₃
    have h₄ : M G * Real.exp (-(BP.time (-s) c+δ)) = (1-lost 1 s c) * (M f * Real.exp (-δ)) := by
      rw [ha.peak,hm,neg_add,Real.exp_add,Real.exp_neg (BP.time (-s) c)]
      field_simp
      ring
    rw [h₄,clip_pressure hg ha.law hr ha.clip h₀ h₁] at h₃
    have h₅ := mul_le_mul_of_nonneg_right (pressure_scale hs hf ha hh hv hm hr ht he hu δ) h₂.le
    have h₆ := pressure_tv hh hf h₀
    rw [tv_symm] at h₆
    linarith only [h₃,h₅,h₆]
  have h₃ := pressure_tv hg hf h₀
  rw [tv_symm] at h₃
  have h₄ : 0 ≤ pressure g (M f * Real.exp (-δ)) := integral_nonneg (fun _ => le_max_right _ _)
  have h₅ : 0 ≤ lost 1 s c := V.Flat.small_nonneg hs' _
  have h₆ : 0 ≤ E := (add_nonneg (FP.tv_nonneg f g) h₅).trans ht
  have h₇ : 0 ≤ 2 * factor 1 s * E * V.ref 1 s (BP.time (-s) c+δ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (factor_pos hs').le) h₆) h₂.le
  linarith only [h₃,mul_nonneg h₅ h₄,h₇,hu,ht]

end Planar.FS

