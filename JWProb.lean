import JWProduct

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
def pos : Measure ℝ := volume.restrict (Ioi 0)
def unit : Measure ℝ := volume.restrict (Ioc 0 1)

def R (n : ℕ) (r : ℝ) := (n:ℝ)*r^(n-1)

theorem R_int (n : ℕ) : Integrable (R n) unit :=
  ((show Continuous (R n) by unfold R; fun_prop).integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem R_mass {n : ℕ} (hn : 0 < n) : (∫ r, R n r ∂unit) = 1 := by
  have hd (r : ℝ) : HasDerivAt (fun s : ℝ => s^n) (R n r) r := by
    simpa [R] using (hasDerivAt_id' r).pow n
  rw [unit,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((show Continuous (R n) by unfold R;fun_prop).intervalIntegrable _ _),
    zero_pow hn.ne',sub_zero,one_pow]

theorem pdf_nn (n : ℕ) (ht : 0 ≤ t) : 0 ≤ pdf n t := by
  unfold pdf; positivity

theorem cdf_bounds (n : ℕ) (x : ℝ) : 0 ≤ cdf n x ∧ cdf n x ≤ 1 := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioc fun _ h => pdf_nn n h.1.le
  rw [← pdf_mass n]
  exact setIntegral_mono_set (pdf_int n)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ h => pdf_nn n (le_of_lt h)))
    (Eventually.of_forall fun _ h => h.1)

theorem cdf_mono (n : ℕ) : Monotone (cdf n) := by
  intro s t h
  exact setIntegral_mono_set ((pdf_int n).mono_set Ioc_subset_Ioi_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ h' => pdf_nn n h'.1.le)
    (Eventually.of_forall fun _ h' => ⟨h'.1,h'.2.trans h⟩)

theorem cdf_int (n m : ℕ) (x : ℝ) :
    Integrable (fun r => R n r * cdf m (x/r)) unit := by
  refine (R_int n).mono' ?_ ?_
  · exact ((show Measurable (R n) by unfold R;fun_prop).mul
      ((cdf_mono m).measurable.comp (measurable_const.div measurable_id))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  have hr' : 0 ≤ r := hr.1.le
  have hu : 0 ≤ R n r := by unfold R; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hu (cdf_bounds m _).1)]
  exact mul_le_of_le_one_right hu (cdf_bounds m _).2
end Planar.JW
