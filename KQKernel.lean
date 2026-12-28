import KQBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch

variable {G : E → ℝ} {e : E} {L r α : ℝ} {b u : E → ℝ} {S C : Set E}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance


/-- Closed annular layer between the two dilate parameters. -/
def annulus (C : Set E) (u : E → ℝ) (α r : ℝ) :=
  C ∩ {x | α*r ≤ u x ∧ u x ≤ r}

theorem annulus_measurable (hC : MeasurableSet C) (hu : Measurable u) (α r : ℝ) :
    MeasurableSet (annulus C u α r) :=
  hC.inter ((measurableSet_le measurable_const hu).inter (measurableSet_le hu measurable_const))

def shellWeight (α w r : ℝ) := if α*r ≤ w ∧ w ≤ r then r⁻¹ else 0

theorem shellWeight_meas {X : Type*} [MeasurableSpace X] {w r : X → ℝ}
    (hw : Measurable w) (hr : Measurable r) (α : ℝ) :
    Measurable (fun x => shellWeight α (w x) (r x)) :=
  Measurable.ite ((measurableSet_le (measurable_const.mul hr) hw).inter
    (measurableSet_le hw hr)) hr.inv measurable_const

theorem shellWeight_nn (w : ℝ) (α : ℝ) (hr : 0 < r) : 0 ≤ shellWeight α w r := by
  unfold shellWeight
  split
  · exact (inv_pos.mpr hr).le
  · exact le_rfl

theorem unit_mem : ∀ᵐ x ∂unit, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc

/-- For w>0 only r ∈ [w,w/α] contributes. Bounding r⁻¹ by w⁻¹
suffices, with no extension of the singular weight across zero. -/
theorem shellWeight_int (hα : 0 < α) (ha : α < 1) (w : ℝ) :
    Integrable (shellWeight α w) unit ∧
    (∫ r, shellWeight α w r ∂unit) ≤ (1-α)/α := by
  by_cases hw : 0 < w
  · let J := Icc w (w/α)
    let g := J.indicator (fun _ => w⁻¹)
    have hg : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top))
    have hgn (x) : 0 ≤ g x := Set.indicator_nonneg (fun y _ => inv_nonneg.mpr hw.le) _
    have hm : (fun r => ‖shellWeight α w r‖) ≤ᵐ[unit] g := by
      filter_upwards [unit_mem] with r hr
      rw [Real.norm_eq_abs,abs_of_nonneg (shellWeight_nn w α hr.1)]
      by_cases h : α*r ≤ w ∧ w ≤ r
      · rw [shellWeight,if_pos h,show g r = w⁻¹ from Set.indicator_of_mem
          (show r ∈ J from ⟨h.2,(le_div_iff₀ hα).mpr (by rw [mul_comm]; exact h.1)⟩) _]
        exact inv_anti₀ hw h.2
      · rw [shellWeight,if_neg h]
        exact hgn r
    have hi : Integrable g unit := hg.integrableOn
    have hsw : Integrable (shellWeight α w) unit :=
      hi.mono' (shellWeight_meas measurable_const measurable_id α).aestronglyMeasurable hm
    have hh : (∫ r, shellWeight α w r ∂unit) ≤ ∫ r, g r ∂unit :=
      integral_mono_ae hsw hi (hm.mono fun _ h => (le_abs_self _).trans h)
    refine ⟨hsw,hh.trans ((setIntegral_le_integral hg (Eventually.of_forall hgn)
      (s:=Ioc (0:ℝ) 1)).trans_eq ?_)⟩
    have hle : w ≤ w/α :=
      (le_div_iff₀ hα).mpr (mul_le_of_le_one_right hw.le ha.le)
    unfold g J
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr hle),smul_eq_mul]
    field_simp
    ring
  · have he : shellWeight α w =ᵐ[unit] (fun _ => (0:ℝ)) := by
      filter_upwards [unit_mem] with r hr
      have hn : ¬ α*r ≤ w := not_le.mpr ((not_lt.mp hw).trans_lt (mul_pos hα hr.1))
      simp [shellWeight,hn]
    refine ⟨(integrable_zero _ _ _).congr he.symm,?_⟩
    rw [integral_congr_ae he,integral_zero]
    exact div_nonneg (sub_nonneg.mpr ha.le) hα.le

end Planar.JW.Patch

