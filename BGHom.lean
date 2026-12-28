import BGEqual
import PRHom

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BG
open ND Dimension
variable {n : ℕ} {A B C : Set (Space n)} {a b r s t : ℝ}

theorem scale_convex (hv : Convex ℝ A) (r : ℝ) : Convex ℝ (dilate A 0 r) := by
  rw [dilate,hom_eq]
  exact hv.affine_image _

theorem hom_rigidity (hn : 0 < n) : PR.HomRigidity n := by
  intro K L S a b r hk hl hc vk vl vc pk _ ha hb _ hm hr he hs
  let d := a+b*r
  have hp : 0 < d := add_pos ha (mul_pos hb hr.1)
  have hr' := inv_pos.mpr hr.1
  have hd' := inv_pos.mpr hp
  have hv : volume.real K = volume.real (dilate L 0 r⁻¹) := by
    change _ = area _
    rw [area_dilate _ _ hr'.le,area,he,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hr.1.ne')]
  have hw : volume.real (dilate S 0 d⁻¹) ≤ volume.real K := by
    change area _ ≤ _
    rw [area_dilate _ _ hd'.le,area,inv_pow,inv_mul_le_iff₀ (pow_pos hp n)]
    exact hs
  have mix : ∀ x ∈ K, ∀ y ∈ dilate L 0 r⁻¹,
      (a/d) • x + (b*r/d) • y ∈ dilate S 0 d⁻¹ := by
    rintro x hx _ ⟨y,hy,rfl⟩
    refine ⟨_,hm x hx y hy,?_⟩
    simp only [hom,smul_zero,add_zero,smul_add,smul_smul]
    congr 2 <;> field_simp [hr.1.ne']
    ring
  obtain ⟨z,hz⟩ := equal_volume hn hk (dilate_compact hl 0 _) (dilate_compact hc 0 _)
    vk (scale_convex vl _) (scale_convex vc _) pk (div_pos ha hp)
    (div_pos (mul_pos hb hr.1) hp) (by rw [← add_div];exact div_self hp.ne') mix hv hw
  refine ⟨(1-r)⁻¹ • (r • z),?_⟩
  have hh := congrArg (fun U : Set (Space n) => (fun x => r • x) '' U) hz
  have hd := (sub_pos.mpr hr.2).ne'
  simpa only [dilate,hom,image_image,smul_zero,add_zero,smul_add,
    smul_inv_smul₀ hr.1.ne',smul_inv_smul₀ hd,image_id'] using hh

end Planar.BG
