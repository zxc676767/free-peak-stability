import KSBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β η m : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

/-- Shrink the input by a fixed arbitrarily small multiplicative slack,
ensuring an admissible family at *every* small budget. -/
def adjust (r d ε : ℝ) := r*Real.sqrt ε/d

theorem adjust_limit (hr : 0<r) (hd : 0<d) :
    Tendsto (adjust r d) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have ht := (((Real.continuous_sqrt.continuousAt (x:=0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))).const_mul r).div_const d
  rw [Real.sqrt_zero,mul_zero,zero_div] at ht
  refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact div_pos (mul_pos hr (Real.sqrt_pos.mpr hε)) hd

theorem under_budget (hr : 0<r) (hd : r*Real.sqrt energy<d) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), V.errorV 0 (lawFn 0 (adjust r d ε)) ≤ ε := by
  have hv := strict_gain.1
  have hp := (mul_pos hr (Real.sqrt_pos.mpr hv)).trans hd
  have ha := adjust_limit hr hp
  have hs : energy < (d/r)^2 := by
    have hlt : Real.sqrt energy < d/r := (lt_div_iff₀' hr).mpr hd
    exact (Real.sq_sqrt hv.le).symm.trans_lt
      (pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : (2:ℕ)≠0))
  filter_upwards [self_mem_nhdsWithin,ha.eventually self_mem_nhdsWithin,
    ha.eventually ((variance_limit (s:=0) (by norm_num)).eventually
    (eventually_lt_nhds hs))] with ε hε hγ hw
  have hγ' : 0<adjust r d ε := hγ
  refine ((div_lt_iff₀ (pow_pos hγ' 2)).mp hw).le.trans_eq ?_
  rw [← mul_pow,adjust,show d/r*(r*Real.sqrt ε/d)=Real.sqrt ε by field_simp;ring,
    Real.sq_sqrt (show 0<ε from hε).le]

end Planar.JW.Patch
