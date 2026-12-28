import ZZMoShape

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ZZ
open Ref XT
variable {n : ℕ} {s t x : ℝ}

/-- At any height with nonnegative logarithmic slope, the right tail has
    strictly more mass than the entire interval to its left. -/
theorem tail_bias (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ht : 0<t)
    (h : (1+(n:ℝ)*s)/(n:ℝ) ≤ (T s t)⁻¹) :
    (∫ y in Ioc 0 t, w n s y) < ∫ y in Ioi t, w n s y := by
  have h₁ : (∫ x in (0:ℝ)..t, w n s (t-x)) ≤ ∫ x in (0:ℝ)..t, w n s (t+x) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht.le ?_ ?_
      (fun _ hx => reflect_le hn ht h (Ioo_subset_Ico_self hx))
    · exact ((w_cont n s).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    exact ((w_cont n s).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hu := lt_add_of_pos_right t ht
  rw [intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_left,
    sub_self,sub_zero,add_zero,intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_of_le hu.le] at h₁
  have hi := (w_int hs).mono_set (Ioi_subset_Ioi ht.le)
  have hr := hi.mono_set (Ioi_subset_Ioi hu.le)
  have h₂ : 0<∫ y in Ioi (t+t), w n s y := by
    have hp (y : ℝ) (hy : y∈Ioi (t+t)) := w_pos n s ((ht.trans hu).trans hy)
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => (hp y hy).le) hr).mpr ?_
    exact (Measure.measure_Ioi_pos volume (t+t)).trans_le
      (measure_mono (fun y hy => ⟨(hp y hy).ne',hy⟩))
  have hd : Disjoint (Ioc t (t+t)) (Ioi (t+t)) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy
  have he := setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) hr
  rw [Ioc_union_Ioi_eq_Ioi hu.le] at he
  rw [he]
  exact h₁.trans_lt (lt_add_of_pos_right _ h₂)

/-- The volume-weighted median of the reciprocal clock lies strictly
    below its mean, throughout the admissible range of s. -/
theorem mode (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    XT.median n s < (1+(n:ℝ)*s)/(n:ℝ) := by
  obtain ⟨ht,hl,hr⟩ := cut_spec hs
  by_contra! h
  exact (tail_bias hn hs ht h).ne (hl.trans hr.symm)

end Planar.ZZ
