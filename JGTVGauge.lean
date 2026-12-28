import HISlice
import HGCorrected

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

/-- A normalized free-peak gauge matching a prescribed affine family of
levels up to one global multiplicative factor r on its density. -/
theorem comparison (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hk : 0<k) (hW : PR.Solid W) (h₀ : 0 ∈ W) (z : Space n) (d : ℝ) :
    ∃ (g : Space n → ℝ) (r : ℝ), Law s g ∧ mean g = Center.mu n s ∧ 0<r ∧
      (∀ y, -d < y → slice g (M f/r) y = shell W z (k*(T s y+T (-s) d))) ∧
      (∀ y, y < -d → slice g (M f/r) y = ∅) := by
  let A := dilate W 0 k
  let B := dilate A 0 (Real.exp (s*d))
  have hB : PR.Solid B := (hW.dilation 0 hk).dilation 0 (Real.exp_pos _)
  have hA₀ : 0 ∈ A := ⟨0,h₀,by simp [hom]⟩
  have hB₀ : 0 ∈ B := ⟨0,hA₀,by simp [hom]⟩
  let m := (volume.real B*moment n (T s) 0)⁻¹
  have hm : 0<m := inv_pos.mpr (mul_pos hB.pos (mass_pos (T_arc s) hs))
  have hv : m*volume.real B*moment n (T s) 0 = 1 := by
    rw [mul_assoc]
    exact inv_mul_cancel₀ (mul_pos hB.pos (mass_pos (T_arc s) hs)).ne'
  let g := TD.gauge s m B z
  obtain ⟨hg,hM,he⟩ := TD.gauge_law hn hs hm hB hB₀ hv z
  let r := M f*Real.exp d/m
  have hp := hf.M_eq.1
  have hr : 0<r := div_pos (mul_pos hp (Real.exp_pos d)) hm
  have heq (y : ℝ) : M f/r*Real.exp (-y)=m*Real.exp (-(d+y)) := by
    rw [neg_add,Real.exp_add,Real.exp_neg d]
    unfold r
    field_simp
    ring
  refine ⟨g,r,hg,he,hr,?_,?_⟩
  · intro y hy
    have hd : 0 < d+y := by linarith only [hy]
    have hslice : slice g (M f/r) y = shell B z (T s (d+y)) := by
      ext x
      rw [HI.slice,mem_setOf_eq,heq]
      exact TD.level_gauge hm hB hB₀ hd
    rw [hslice,V.Free.shell_scale A z s d y]
    simp only [A,shell,dilate,image_image,hom,smul_zero,add_zero,smul_smul,BP.high,
      mul_comm (T s y+T (-s) d) k]
  · intro y hy
    refine Set.eq_empty_iff_forall_not_mem.mpr ?_
    intro x hx
    rw [HI.slice,mem_setOf_eq,heq] at hx
    have hh : 1 < Real.exp (-(d+y)) := Real.one_lt_exp_iff.mpr (by linarith only [hy])
    exact (not_le.mpr (lt_mul_of_one_lt_right hm hh)) (hx.trans ((hg.M_eq.2 x).trans_eq hM))

end Planar.JGTV
