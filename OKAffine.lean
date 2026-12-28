import OKMoving
import JIInvariant

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {n : ℕ} {f g : Space n → ℝ}
open JI
variable (A : Space n ≃ₗ[ℝ] Space n) (z : Space n)

theorem affine_tv (hf : Law s f) (hg : Law s g) :
    tv (imageDensity A z f) (imageDensity A z g) = tv f g := by
  have hm : Measurable (fun x => |f (JI.back A z x)-g (JI.back A z x)|) :=
    continuous_abs.measurable.comp ((hf.usc.measurable.comp (back_cont A z).measurable).sub
      (hg.usc.measurable.comp (back_cont A z).measurable))
  have he := integral_map (move_cont A z).measurable.aemeasurable
    (hm.aestronglyMeasurable (μ:=volume.map (move A z)))
  rw [volume_move,integral_smul_measure,ENNReal.toReal_ofReal (JI.scale_pos A).le,smul_eq_mul] at he
  simp only [back_move] at he
  unfold tv imageDensity
  simp_rw [← mul_sub,abs_mul,abs_of_pos (JI.scale_pos A),integral_const_mul,he]

theorem undo (f : Space n → ℝ) :
    imageDensity A.symm (-(A.symm z)) (imageDensity A z f) = f := by
  have he : JI.back A.symm (-(A.symm z)) = move A z := by
    ext x; simp [JI.back,move]
  have hs : JI.scale A.symm * JI.scale A = 1 := by
    rw [JI.scale,JI.scale,← abs_mul,← LinearEquiv.coe_det,← LinearEquiv.coe_det,
      LinearEquiv.det_symm]
    have hd : LinearMap.det A.toLinearMap ≠ 0 := by rw [← LinearEquiv.coe_det];exact Units.ne_zero _
    simp [hd]
  ext x
  rw [imageDensity,imageDensity,he,back_move,← mul_assoc,hs,one_mul]

theorem affine_le (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) :
    FP.dist s (imageDensity A z f) ≤ FP.dist s f := by
  refine FP.lower hf hn hs ?_
  intro g hg he
  exact (FP.upper (image_law A z hg) ((preserved A z hg).1.trans he)).trans_eq
    (affine_tv A z hf hg)

theorem affine_dist (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) :
    FP.dist s (imageDensity A z f) = FP.dist s f := by
  refine le_antisymm (affine_le A z hn hs hf) ?_
  have h := affine_le A.symm (-(A.symm z)) hn hs (image_law A z hf)
  rwa [undo] at h

end Planar.OK
