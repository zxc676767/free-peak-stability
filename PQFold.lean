import PJResult
import PEFacet

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PQ
open Dimension NP NJ KY LD LY OD PJ
variable {G : Profile₂} {p q : Dual 2} {a b x y z : Space 2}
  {A B c t r : ℝ} {ω : Dir 2}

def fold (c t : ℝ) := max ((1-c)⁻¹*(t-c)) (-(c⁻¹)*(t-c))

theorem fold_cont (c : ℝ) : Continuous (fold c) := by unfold fold; fun_prop

theorem fold_nn (hc : c ∈ Icc (0:ℝ) 1) (t : ℝ) : 0 ≤ fold c t := by
  rcases le_total c t with h|h
  · exact le_max_of_le_left (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hc.2)) (sub_nonneg.mpr h))
  exact le_max_of_le_right (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr
    (inv_nonneg.mpr hc.1)) (sub_nonpos.mpr h))

private theorem fold_iff (hc : c ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) :
    fold c t ≤ r ↔ t ∈ Icc (c-c*r) (c+(1-c)*r) := by
  have h₁ : (1-c)⁻¹*(t-c) ≤ r ↔ t ≤ c+(1-c)*r := by
    rcases hc.2.eq_or_lt with h|h
    · rw [h,sub_self,inv_zero,zero_mul,zero_mul,add_zero]
      exact iff_of_true hr ht.2
    rw [inv_mul_le_iff₀ (sub_pos.mpr h)]
    constructor <;> intro h' <;> linarith only [h']
  have h₂ : -(c⁻¹)*(t-c) ≤ r ↔ c-c*r ≤ t := by
    rcases hc.1.eq_or_lt with h|h
    · rw [← h,inv_zero,neg_zero,zero_mul,zero_mul,sub_zero]
      exact iff_of_true hr ht.1
    rw [neg_mul,← mul_neg,inv_mul_le_iff₀ h]
    constructor <;> intro h' <;> linarith only [h']
  rw [fold,max_le_iff,h₁,h₂,and_comm,mem_Icc]

theorem fold_one (hc : c ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : fold c t ≤ 1 := by
  rw [fold_iff hc ht zero_le_one,mul_one,mul_one,sub_self,add_sub_cancel]
  exact ht

attribute [local instance] LB.unit_prob

/-- Folding both subintervals onto the unit interval preserves uniform
measure. The two endpoint choices have one vanishing branch. -/
theorem fold_map (hc : c ∈ Icc (0:ℝ) 1) : LB.unit.map (fold c) = LB.unit := by
  apply Measure.ext_of_Iic
  intro r
  rw [Measure.map_apply (fold_cont c).measurable measurableSet_Iic,
    LB.unit,JW.unit,Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.restrict_apply ((fold_cont c).measurable measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge r 0 with hr|hr
  · have h₁ : fold c ⁻¹' Iic r ∩ Icc (0:ℝ) 1 = ∅ :=
      eq_empty_of_forall_not_mem fun t ht => not_le_of_gt (hr.trans_le (fold_nn hc t)) ht.1
    have h₂ : Iic r ∩ Icc (0:ℝ) 1 = ∅ :=
      eq_empty_of_forall_not_mem fun _ ht => not_le_of_gt (hr.trans_le ht.2.1) ht.1
    rw [h₁,h₂]
  let u := min 1 r
  have hu : 0 ≤ u := le_min zero_le_one hr
  have hu' : u ≤ 1 := min_le_left _ _
  have h₁ : fold c ⁻¹' Iic r ∩ Icc (0:ℝ) 1 = Icc (c-c*u) (c+(1-c)*u) := by
    ext t
    constructor
    · intro ht
      exact (fold_iff hc ht.2 hu).mp (le_min (fold_one hc ht.2) ht.1)
    intro ht
    have hl := mul_le_of_le_one_right hc.1 hu'
    have hh := mul_le_of_le_one_right (sub_nonneg.mpr hc.2) hu'
    have ht' : t ∈ Icc (0:ℝ) 1 :=
      ⟨(sub_nonneg.mpr hl).trans ht.1,ht.2.trans (by linarith only [hh])⟩
    exact ⟨((fold_iff hc ht' hu).mpr ht).trans (min_le_right _ _),ht'⟩
  have h₂ : Iic r ∩ Icc (0:ℝ) 1 = Icc 0 u := by
    ext t
    exact ⟨fun h => ⟨h.2.1,le_min h.2.2 h.1⟩,fun h =>
      ⟨h.2.trans (min_le_right _ _),h.1,h.2.trans hu'⟩⟩
  rw [h₁,h₂,Real.volume_Icc,Real.volume_Icc,sub_zero]
  congr 1
  ring

end Planar.PQ
