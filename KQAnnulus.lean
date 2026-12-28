import KQKernel
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch

variable {G : E → ℝ} {e : E} {L r α : ℝ} {b u : E → ℝ} {S C : Set E}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance

def shellCost (G u : E → ℝ) (α : ℝ) (z : E × ℝ) :=
  G z.1 * shellWeight α (u z.1) z.2

theorem shellCost_int (hG : Integrable G) (hu : Measurable u)
    (hα : 0 < α) (ha : α < 1) (C : Set E) :
    Integrable (shellCost G u α) ((volume.restrict C).prod unit) := by
  have hi : Integrable G (volume.restrict C) := hG.integrableOn
  have hm : AEStronglyMeasurable (shellCost G u α) ((volume.restrict C).prod unit) :=
    hi.1.fst.mul (shellWeight_meas (hu.comp measurable_fst) measurable_snd α).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall (fun x => (shellWeight_int hα ha (u x)).1.const_mul (G x)),
    (hi.abs.mul_const ((1-α)/α)).mono' hm.norm.integral_prod_right' ?_⟩
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have h : (∫ r, ‖shellCost G u α (x,r)‖ ∂unit) =
      |G x| * ∫ r, shellWeight α (u x) r ∂unit := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [unit_mem] with r hr
    rw [shellCost,Real.norm_eq_abs,abs_mul,abs_of_nonneg (shellWeight_nn _ _ hr.1)]
  rw [h]
  exact mul_le_mul_of_nonneg_left (shellWeight_int hα ha _).2 (abs_nonneg _)

theorem shellCost_slice (G : E → ℝ) (C : Set E) (hu : Measurable u) (α r : ℝ) :
    (∫ x in C, shellCost G u α (x,r)) = (∫ x in annulus C u α r, G x)/r := by
  let T := {x | α*r ≤ u x ∧ u x ≤ r}
  have ht : MeasurableSet T :=
    (measurableSet_le measurable_const hu).inter (measurableSet_le hu measurable_const)
  have he : (fun x => shellCost G u α (x,r)) = T.indicator (fun x => G x/r) := by
    funext x
    by_cases hx : α*r ≤ u x ∧ u x ≤ r
    · rw [Set.indicator_of_mem (show x ∈ T from hx),shellCost,shellWeight,if_pos hx,div_eq_mul_inv]
    · rw [Set.indicator_of_not_mem (show x ∉ T from hx),shellCost,shellWeight,if_neg hx,mul_zero]
  rw [he,integral_indicator ht,Measure.restrict_restrict ht,inter_comm,integral_div]
  rfl

/-- Averaging annular layers with the singular radial measure dr/r.
The estimate follows by integrating over the radial parameter first. -/
theorem annulus_average (hG : Integrable G) (h₀ : ∀ x, 0 ≤ G x)
    (_hC : MeasurableSet C) (hu : Measurable u) (hα : 0 < α) (ha : α < 1) :
    IntegrableOn (fun r => (∫ x in annulus C u α r, G x)/r) (Ioc (0:ℝ) 1) ∧
    (∫ r in Ioc (0:ℝ) 1, (∫ x in annulus C u α r, G x)/r) ≤
      ((1-α)/α)*(∫ x in C, G x) := by
  have hi := shellCost_int hG hu hα ha C
  have he : (fun r => (∫ x in annulus C u α r, G x)/r) =
      (fun r => ∫ x in C, shellCost G u α (x,r)) :=
    funext fun r => (shellCost_slice G C hu α r).symm
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  refine (integral_prod_symm _ hi).symm.trans_le ((integral_prod _ hi).trans_le ?_)
  rw [← integral_const_mul]
  refine integral_mono hi.integral_prod_left
    ((hG.integrableOn (s:=C)).const_mul _) (fun x => ?_)
  simp only [shellCost,integral_const_mul]
  rw [mul_comm _ (G x)]
  exact mul_le_mul_of_nonneg_left (shellWeight_int hα ha _).2 (h₀ x)

end Planar.JW.Patch

