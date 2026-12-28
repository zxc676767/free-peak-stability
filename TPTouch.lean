import TPModel

/-! A supporting gauge built from the crossed level itself. Its levels
are nested with the original levels on both sides of the crossing. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TD
open Ref CX BP ND Dimension BL
variable {n : ℕ} {s m t r a b u v : ℝ} {f g : Space n → ℝ}
variable {K : Set (Space n)} {z x y : Space n}

theorem scale_in (hf : Law s f) (hz : f z = M f) (ht : 0 < t) (htr : t ≤ r) :
    dilate (level f r) z (T s t / T s r) ⊆ level f t := by
  have hr := T_pos s (ht.trans_le htr)
  have h₁ := (div_pos (T_pos s ht) hr).le
  have h₂ := sub_nonneg.mpr ((div_le_one hr).mpr ((T_strict s).monotone htr))
  rintro _ ⟨u,hu,rfl⟩
  exact hf.level_mix h₁ h₂ (by ring)
    (by rw [T_zero,mul_zero,add_zero,div_mul_cancel₀ _ hr.ne'])
    u hu z (mode_level hz hf le_rfl)

theorem scale_out (hf : Law s f) (hz : f z = M f) (hr : 0 < r) (hrt : r ≤ t) :
    level f t ⊆ dilate (level f r) z (T s t / T s r) := by
  intro x hx
  refine ⟨_,scale_in hf hz hr hrt (mem_image_of_mem _ hx),?_⟩
  rw [PR.hom_comp,div_mul_div_cancel₀ (T_pos s hr).ne',div_self (T_pos s (hr.trans_le hrt)).ne']
  simp [hom]

def base (s : ℝ) (f : Space n → ℝ) (z : Space n) (r : ℝ) :=
  (fun x => -z + x) '' dilate (level f r) z (T s r)⁻¹

theorem base_solid (hf : Law s f) (hr : 0 < r) (z : Space n) :
    PR.Solid (base s f z r) :=
  let hk : PR.Solid (level f r) := ⟨hf.level_compact _,hf.level_convex _,hf.vol_pos hr⟩
  (hk.dilation z (inv_pos.mpr (T_pos s hr))).translate _

theorem base_zero (hf : Law s f) (hz : f z = M f) (hr : 0 < r) :
    0 ∈ base s f z r := by
  refine ⟨_,⟨_,mode_level hz hf hr.le,rfl⟩,?_⟩
  rw [hom,← add_smul,add_sub_cancel,one_smul]
  exact neg_add_cancel _

theorem base_vol (hs : 0 < 1+(n:ℝ)*s) (hr : 0 < r) (z : Space n)
    (he : M f * volume.real (level f r) = normC n s * (T s r)^n) :
    M f * volume.real (base s f z r) * moment n (T s) 0 = 1 := by
  have hv : volume.real (base s f z r) = (T s r)⁻¹ ^ n * volume.real (level f r) := by
    rw [base,PR.vol_translate]
    exact area_dilate _ _ (inv_pos.mpr (T_pos s hr)).le
  rw [hv,mul_left_comm (M f),he,inv_pow,mul_left_comm,inv_mul_cancel₀
    (pow_ne_zero _ (T_pos s hr).ne'),mul_one,ref_mass hs]

theorem shell_base :
    shell (base s f z r) z (T s t) = dilate (level f r) z (T s t / T s r) := by
  rw [shell,base,image_image,div_eq_mul_inv,← PR.dilate_comp]
  refine congrArg (fun p : Space n → Space n => p '' dilate (level f r) z (T s r)⁻¹) ?_
  funext v
  ext i
  simp [hom]
  ring

end Planar.TD
