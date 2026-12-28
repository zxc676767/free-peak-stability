import VLog

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Free
open BP Ref ND Dimension
variable {n : ℕ} {s c d R : ℝ} {f g : Space n → ℝ}
  {z : Space n} {K : Set (Space n)}


private theorem min_int (hf : Law s f) (hg : Law s g) :
    Integrable (fun x => min (f x) (g x)) volume := by
  refine hf.integrable.mono' (hf.usc.measurable.min hg.usc.measurable).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (le_min (hf.nonneg x) (hg.nonneg x))]
  exact min_le_left _ _

private theorem overlap (hf : Law s f) (hg : Law s g) :
    BL.tv f g = 1 - ∫ x, min (f x) (g x) := by
  have he : (fun x => |f x-g x|) = fun x => (f x+g x)-2*min (f x) (g x) := by
    funext x
    rcases le_total (f x) (g x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h];ring
    rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h];ring
  have hi : Integrable (fun x => f x+g x) volume := hf.integrable.add hg.integrable
  have hj : Integrable (fun x => 2 * min (f x) (g x)) volume := (min_int hf hg).const_mul _
  rw [BL.tv,he,integral_sub hi hj,
    integral_add hf.integrable hg.integrable,integral_const_mul,hf.mass,hg.mass]
  ring

theorem tv_cap (hf : Law s f) (hg : Law s g) (hr : 0 < R) (hr' : R ≤ 1)
    (he : ∀ x, R*f x = min (R*M f) (g x)) :
    (1-R)*(1-M f*volume.real (level f 0)) ≤ BL.tv f g ∧ BL.tv f g ≤ 1-R := by
  rw [overlap hf hg]
  let a := (level f 0).indicator (fun _ => M f)
  have hk := hf.level_compact 0
  have ha : Integrable a volume := (integrable_indicator_iff hk.measurableSet).mpr
    (integrableOn_const.mpr (Or.inr hk.measure_lt_top))
  have hb : (∫ x, a x) = M f * volume.real (level f 0) := by
    unfold a
    rw [integral_indicator_const _ hk.measurableSet,smul_eq_mul,mul_comm]
  have hu (x) : min (f x) (g x) ≤ R*f x + (1-R)*a x := by
    by_cases hx : x ∈ level f 0
    · have hx' : M f ≤ f x := by simpa [level] using hx
      rw [le_antisymm (hf.M_eq.2 x) hx', show a x = M f from indicator_of_mem hx _]
      linarith only [min_le_left (M f) (g x)]
    have hx' : f x < M f := lt_of_not_ge (by simpa [level] using hx)
    have hg' : g x = R*f x := by
      rcases min_choice (R*M f) (g x) with h|h
      · exact ((mul_lt_mul_of_pos_left hx' hr).ne ((he x).trans h)).elim
      exact ((he x).trans h).symm
    rw [show a x = 0 from indicator_of_not_mem hx _,mul_zero,add_zero,← hg']
    exact min_le_right _ _
  have hl (x) : R*f x ≤ min (f x) (g x) :=
    le_min (mul_le_of_le_one_left (hf.nonneg x) hr') ((he x).trans_le (min_le_right _ _))
  have hi : Integrable (fun x => min (f x) (g x)) volume := min_int hf hg
  have hs := integral_mono hi ((hf.integrable.const_mul R).add (ha.const_mul (1-R))) hu
  have ht := integral_mono (hf.integrable.const_mul R) hi hl
  simp only [Pi.add_apply] at hs
  rw [integral_add (hf.integrable.const_mul R) (ha.const_mul (1-R)),
    integral_const_mul,integral_const_mul,hf.mass,hb] at hs
  rw [integral_const_mul,hf.mass] at ht
  constructor <;> linarith only [hs,ht]

end Planar.V.Free
