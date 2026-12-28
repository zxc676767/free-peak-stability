import HIHeight
import HGBase
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HI
open Dimension ND Ref BP BL PR
variable {n m : ℕ} {s c t u v a b r y y' : ℝ} {f g : Space n → ℝ}

open HG

def slice (f : Space n → ℝ) (a y : ℝ) := {x | a*Real.exp (-y) ≤ f x}

theorem gap_slice (ha : 0 < a) (hf : Law s f) (hg : Law s g) (y : ℝ) :
    gap a f g y = delta (slice f a y) (slice g a y) * (a*Real.exp (-y)) := by
  let E := slice f a y
  let F := slice g a y
  let w := a*Real.exp (-y)
  have hw : 0<w := mul_pos ha (Real.exp_pos _)
  have hE : IsCompact E := hf.compact_ge hw
  have hF : IsCompact F := hg.compact_ge hw
  have hi {A B : Set (Space n)} (hA : IsCompact A) (hB : IsCompact B) :
      Integrable ((A \ B).indicator (fun _ => w)) volume :=
    (integrable_indicator_iff (hA.measurableSet.diff hB.measurableSet)).mpr
      (integrableOn_const.mpr (Or.inr (lt_of_le_of_lt (measure_mono diff_subset) hA.measure_lt_top)))
  have he : (fun x => |layer a f (y,x)-layer a g (y,x)|) =
      fun x => (E \ F).indicator (fun _ => w) x + (F \ E).indicator (fun _ => w) x := by
    funext x
    change |(if x ∈ E then w else 0)-(if x ∈ F then w else 0)| = _
    by_cases hx : x ∈ E <;> by_cases hy : x ∈ F <;>
      simp [indicator,hx,hy,abs_of_pos hw]
  rw [gap,he,integral_add (hi hE hF) (hi hF hE),
    integral_indicator_const _ (hE.measurableSet.diff hF.measurableSet),
    integral_indicator_const _ (hF.measurableSet.diff hE.measurableSet),
    smul_eq_mul,smul_eq_mul,← add_mul]
  rfl

theorem good (ha : 0<a) (hf : Law s f) (hg : Law s g)
    (u : ℝ) : ∃ y ∈ Ioo u (u+1), a*Real.exp (-y) ≠ M g ∧
      delta (slice f a y) (slice g a y) * (a*Real.exp (-(u+1))) ≤ 2*tv f g := by
  let J := Ioo u (u+1)
  let μ : Measure ℝ := volume.restrict J
  haveI hprob : IsProbabilityMeasure μ := by
    constructor
    simp [μ,J,Real.volume_Ioo]
  obtain ⟨hi,he⟩ := height_tv ha hf hg
  have ht : ∀ᵐ y ∂μ, y ∈ J ∧ a*Real.exp (-y) ≠ M g := by
    have hp : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ -Real.log (M g/a) :=
      by simp [ae_iff]
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet J from measurableSet_Ioo),
      ae_restrict_of_ae hp] with y hy hy'
    refine ⟨hy,fun eq => hy' ?_⟩
    rw [← eq,mul_div_cancel_left₀ _ ha.ne',Real.log_exp,neg_neg]
  obtain ⟨y,hy,hy'⟩ := exists_not_mem_null_le_integral (μ:=μ) (hi.integrableOn (s:=J)) ht
  have hy : y ∈ J ∧ a*Real.exp (-y) ≠ M g := not_not.mp hy
  have hlo := integral_mono_measure (Measure.restrict_le_self (s:=J) (μ:=volume))
    (Eventually.of_forall (gap_nn a f g)) hi
  have hm : gap a f g y ≤ 2*tv f g := hy'.trans (hlo.trans_eq he)
  refine ⟨y,hy.1,hy.2,?_⟩
  rw [gap_slice ha hf hg] at hm
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg hy.1.2.le)) ha.le) (delta_nn _ _)) hm

end Planar.HI
