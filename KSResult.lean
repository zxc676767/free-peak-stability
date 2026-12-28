import KSAdjust
import KSHeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β η m : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

theorem GlobalBound.for_all_small (h : GlobalBound) (hr : r<numerator/Real.sqrt energy) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), r < FP.modulus 3 0 ε / Real.sqrt ε := by
  have hp := Real.sqrt_pos.mpr strict_gain.1
  have hv : 0<numerator/Real.sqrt energy := lt_trans (by norm_num) strict_gain.2
  obtain ⟨q,hq,hq'⟩ := exists_between (max_lt hr hv)
  obtain ⟨hl,hq₀⟩ := max_lt_iff.mp hq
  obtain ⟨d,hd,hd'⟩ := exists_between ((lt_div_iff₀ hp).mp hq')
  have hd₀ := (mul_pos hq₀ hp).trans hd
  have ha := adjust_limit hq₀ hd₀
  filter_upwards [self_mem_nhdsWithin,ha.eventually self_mem_nhdsWithin,
    ha.eventually (h.law_dist hd₀ hd'),under_budget hq₀ hd] with ε he hγ hv hb
  have hf := (normalized (by norm_num : 0<1+3*(0:ℝ))
    (show 0<adjust q d ε from hγ).le).1
  have hm := hv.trans (HB.modulus_le (by norm_num) (by norm_num) hf hb)
  rw [adjust,mul_div_cancel₀ _ hd₀.ne'] at hm
  exact hl.trans_le ((le_div_iff₀ (Real.sqrt_pos.mpr he)).mpr hm)

/-- The lower limit is taken in the extended reals so that no external
upper bound in dimension three is needed. -/
theorem GlobalBound.liminf_lower (h : GlobalBound) :
    ((numerator/Real.sqrt energy : ℝ) : EReal) ≤
      liminf (fun ε => ((FP.modulus 3 0 ε/Real.sqrt ε : ℝ) : EReal)) (𝓝[>] (0:ℝ)) := by
  by_contra! ht
  obtain ⟨r,hr,h₁⟩ := EReal.lt_iff_exists_real_btwn.mp ht
  apply not_le_of_gt hr
  refine le_liminf_of_le (h:=?_)
  filter_upwards [h.for_all_small (EReal.coe_lt_coe_iff.mp h₁)] with ε he
  exact EReal.coe_le_coe_iff.mpr he.le

theorem GlobalBound.strict_liminf (h : GlobalBound) :
    ((261356/1000000 : ℝ) : EReal) <
      liminf (fun ε => ((FP.modulus 3 0 ε/Real.sqrt ε : ℝ) : EReal)) (𝓝[>] (0:ℝ)) :=
  (EReal.coe_lt_coe_iff.mpr strict_gain.2).trans_le h.liminf_lower

theorem GlobalBound.uniform_improvement (h : GlobalBound) :
    ∃ b : ℝ, 261356/1000000 < b ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), b < FP.modulus 3 0 ε/Real.sqrt ε := by
  obtain ⟨b,hb,hb'⟩ := exists_between strict_gain.2
  exact ⟨b,hb,h.for_all_small hb'⟩

end Planar.JW.Patch
