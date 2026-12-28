import NAMeas
import NAGap
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NA
open Dimension ND Ref JS HG HI
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

def cost (s u v a : ℝ) (A B : Set (Space n)) (g : Space n → ℝ) :=
  (∫ y, priceGap s u v a A B g y)/2

theorem cost_nn (ha : 0<a) (s u v : ℝ) (A B : Set (Space n)) (g : Space n → ℝ) :
    0 ≤ cost s u v a A B g :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (HG.delta_nn ..)
    (mul_pos ha (Real.exp_pos _)).le) (by norm_num)

theorem cost_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (h : Cross s u v (profile s f) (secant s u v f)) (hg : Law s g) :
    Integrable (priceGap s u v (M f) (level f u) (level f v) g) ∧
    |cost s u v (M f) (level f u) (level f v) g - BL.tv f g| ≤ JS.residual s u v f/2 := by
  have hu := PR.level_solid hf h.left
  have hv := PR.level_solid hf (h.left.trans h.right)
  have hm := delta_measurable (family_mono hu hv (PR.nested hf h.right.le) s h.right)
    (slice_mono g hf.M_eq.1) (family_compact hu hv s u v)
    (fun _ => hg.compact_ge (mul_pos hf.M_eq.1 (Real.exp_pos _)))
  let P := priceGap s u v (M f) (level f u) (level f v) g
  have mp : Measurable P := hm.mul (measurable_const.mul (measurable_id.neg.exp))
  have ip : Integrable (penalty s u v f) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (diff_zero hs h.first h.second).1.abs
  obtain ⟨ig,eg⟩ := height_tv hf.M_eq.1 hf hg
  have he := gap_bound hn hf h hg
  have id : Integrable (fun y => P y - gap (M f) f g y) := by
    refine ip.mono' (mp.aestronglyMeasurable.sub ig.aestronglyMeasurable) ?_
    simpa only [Real.norm_eq_abs] using he
  have iP : Integrable P := by
    exact (id.add ig).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)
  have hl := abs_integral_le_integral_abs.trans (integral_mono_ae id.abs ip he)
  rw [integral_sub iP ig,eg,penalty,integral_indicator measurableSet_Ioi] at hl
  have hr : (∫ y in Ioi (0:ℝ), |JS.diff n (profile s f) (secant s u v f) y|) ≤
      JS.residual s u v f :=
    integral_mono (diff_zero hs h.first h.second).1.abs (weight_int hs h.first h.second)
      (fun y => le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
  refine ⟨iP,?_⟩
  change |(∫ y, P y)/2 - BL.tv f g| ≤ _
  rw [abs_le] at hl ⊢
  constructor <;> linarith
end Planar.NA
