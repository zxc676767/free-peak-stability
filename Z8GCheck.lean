import Z8FScalar
import Z8GCells

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)

open Z8D QC

/-- The only numerical input is the pair of inequalities on the restricted
parameter sets. The far negative tail is handled directly by moments. -/
theorem check_of_valid (hv : Valid) : Z8F.Check := by
  intro p q C y k s hk ht
  obtain ⟨a,b,ha,hb,hA,hy,h₁,h₂⟩ := s.sides
  have hcap := h₁.trans (spread_cap s.hp s.hq s.hpq ⟨ha.1.le,ha.2⟩ ⟨hb.1.le,hb.2⟩)
  rcases le_or_gt 0 y with h|h
  · exact (hv.1 (q:=q) ⟨s.hp,s.hq,s.hpq,s.hC,hcap,hk,ht,h,
      fun hL => lift_positive s.hp s.hq s.hpq hA hb.1.le hb.2 hL h₁ hy⟩).le
  have hu := neg_pos.mpr h
  have hu' : C*(-y) = b-a := by rw [mul_neg,hy,neg_sub]
  obtain ⟨hC,hL,hL',hp⟩ := split_negative s.hp s.hq s.hpq hA hb.2 rfl hu s.hC hu'
  rcases le_or_gt (-y) 3 with ht'|ht'
  · have hn : negative p q C (-y) k :=
      ⟨s.hp,hp,s.hq,s.hpq,s.hC,hcap,hk,ht,⟨hu,ht'⟩,hL',hC,
        negative_branch s.hp s.hq s.hpq s.hC hu hA hb hu' h₂⟩
    simpa only [neg_neg] using (hv.2 hn).le
  have hp' : p ≤ 1/10 := by
    have hh := cantelli s.hp s.hq ha.1.le hb.1.le s.hC hu.le hu'
      (div_nonneg hb.1.le (sq_nonneg q)) h₂
    linarith only [hh,s.hpq,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht'.le 2) s.hp.le]
  have hC' : C*(-y) ≤ 1 := by linarith only [hC,s.hpq,s.hp,mul_pos s.hq hL]
  exact (far_tail hp' s.hC.le ht'.le hC' hk.1 _).le

end Planar.Z8G
