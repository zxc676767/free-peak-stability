import BPBase
import BLVolumes
import CXRigid
import BPChange

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

variable {K : Set (Space n)} {x y z : Space n} {r t : ℝ}

theorem mode_level (hx : f z = M f) (hf : Law s f) (ht : 0 ≤ t) : z ∈ level f t := by
  change M f * Real.exp (-t) ≤ f z
  rw [hx]
  exact mul_le_of_le_one_right hf.M_eq.1.le (Real.exp_le_one_iff.mpr (by linarith))

theorem low_model (hf : Law s f) (ha : 0 < a) (hsa : s*a < 1)
    (hp : ProfileOf f (BP.low s a)) :
    PR.Model (level f) (Ioi 0) (BP.low s a) := by
  let u := time s a
  have hu : T s u = a := T_time ⟨ha,hsa⟩
  have hu' : 0 < u := (T_strict s).lt_iff_lt.mp (by rw [hu,T_zero];exact ha)
  obtain ⟨z,hz⟩ := hf.attained
  have hk : PR.Solid (level f u) := ⟨hf.level_compact _,hf.level_convex _,hf.vol_pos hu'⟩
  apply PR.model_of_dilates hk (mode_level hz hf hu'.le) ha
  intro t ht
  change 0 < t at ht
  have hg : BP.low s a u = a := by rw [BP.low,hu,min_self]
  have hr := (div_pos ((low_arc s ha).pos t ht) ha).le
  apply hf.level_eq ht (dilate_compact (hf.level_compact u) z _)
  · rcases le_total t u with h|h
    · have h1 := (T_strict s).monotone h
      rw [hu] at h1
      rw [BP.low,min_eq_left h1]
      have h2 := sub_nonneg.mpr ((div_le_one ha).mpr h1)
      rintro _ ⟨w,hw,rfl⟩
      exact hf.level_mix (div_pos (T_pos s ht) ha).le h2 (by ring)
        (by rw [hu,T_zero,mul_zero,add_zero,div_mul_cancel₀ _ ha.ne'])
        w hw z (mode_level hz hf le_rfl)
    · have h1 := (T_strict s).monotone h
      rw [hu] at h1
      rw [BP.low,min_eq_right h1,div_self ha.ne',PR.dilate_one]
      exact fun w hw => hf.level_iff.mpr ⟨(hf.level_iff.mp hw).1,(hf.level_iff.mp hw).2.trans h⟩
  · change _ ≤ area (dilate _ _ _)
    rw [area_dilate _ _ hr,area]
    apply le_of_eq
    apply mul_left_cancel₀ hf.M_eq.1.ne'
    rw [hp t ht,mul_left_comm (M f),hp u hu',hg,div_pow,← mul_div_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]

theorem low_geometry (hf : Law s f) (ha : 0 < a) (hsa : s*a < 1) :
    ProfileOf f (BP.low s a) ↔ PR.Model (level f) (Ioi 0) (BP.low s a) :=
  ⟨low_model hf ha hsa,fun h => (model_volume hf (low_arc s ha) h).1⟩

theorem linear_model (hf : Law s f) (hl : LinearLevels s f z) :
    PR.Model (level f) (Ioi 0) (T s) := by
  have hk : PR.Solid (level f 1) := ⟨hf.level_compact _,hf.level_convex _,hf.vol_pos one_pos⟩
  apply PR.model_of_dilates hk (mode_level hl.1 hf zero_le_one) (T_pos s one_pos)
  intro t ht
  rcases lt_trichotomy t 1 with h|h|h
  · exact hl.2 t 1 ht h
  · rw [h,div_self (T_pos s one_pos).ne',PR.dilate_one]
  rw [hl.2 1 t one_pos h,PR.dilate_comp,div_mul_div_cancel₀ (T_pos s one_pos).ne',
    div_self (T_pos s ht).ne',PR.dilate_one]

end Planar.BL
