import FLTrade
import FSRef

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension V.Free FL
variable {s c δ E t R d : ℝ} {f g G h : Space 1 → ℝ}

theorem pressure_scale (hs : 0 < 1+s) (hf : Law s f) (ha : Approx s c g G)
    (hh : Law s h) (hv : BL.mean h = Center.mu 1 s) (hm : M g = M f)
    (hr : 0 < 1-lost 1 s c) (ht : BL.tv f g + lost 1 s c ≤ E)
    (he : factor 1 s * E ≤ 1/2) (hu : BL.tv f h ≤ E) (δ : ℝ) :
    -(2 * factor 1 s * E) ≤
      1-M f*Real.exp (-δ)/(M h * Real.exp (-(BP.time (-s) c+δ))) := by
  have hs' := one hs
  have hp := ha.src.M_eq.1
  have hq := hh.M_eq.1
  have hl : lost 1 s c ≤ E := by linarith only [ht,FP.tv_nonneg f g]
  have hl' : 0 ≤ lost 1 s c := V.Flat.small_nonneg hs' _
  have hg : BL.tv g G ≤ lost 1 s c := by
    have hi := (tv_cap ha.src ha.law hr (sub_le_self 1 hl') ha.clip).2
    rwa [sub_sub_cancel] at hi
  have h₁ : (1-M h/M G) * V.ref 1 s 1 ≤ 2*E := by
    apply (gauge_tv ha.law hh one_pos hs' ha.mean hv one_pos).trans
    apply (triangle ha.law hf hh).trans
    rw [tv_symm G f]
    linarith only [triangle hf ha.src ha.law,hg,ht,hu]
  have h₂ := scale_lower (hl'.trans hl) hs' h₁ he
  have h₃ : 0 < 1-E := by
    have h₄ : 0 ≤ 2 / V.ref 1 s 1 * E :=
      mul_nonneg (div_nonneg (by norm_num) (ref_pos hs' one_pos).le) (hl'.trans hl)
    rw [factor,add_mul,one_mul] at he
    linarith only [h₄,he]
  have h₄ := div_pos hq ha.law.M_eq.1
  have h₅ := inv_anti₀ (mul_pos h₃ h₄)
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hl 1) h₄.le)
  have heq : M f*Real.exp (-δ)/(M h * Real.exp (-(BP.time (-s) c+δ))) =
      ((1-lost 1 s c)*(M h/M G))⁻¹ := by
    rw [← hm,ha.peak,neg_add,Real.exp_add,Real.exp_neg (BP.time (-s) c)]
    field_simp
    ring
  rw [heq]
  exact h₂.trans (sub_le_sub_left h₅ 1)

end Planar.FS

