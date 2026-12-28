import LBVertex

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

open scoped Pointwise
open HG
variable {x : E} {C A U R p : ℝ} {K L : Set E}

theorem control (hs : 0<1+2*s) (hu : 0<u) (hC : 0<C) :
    ∃ D>0, ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ (g : E → ℝ), Law s g →
      tv (lawFn s u c) g ≤ C*c → ∀ (z : E) (K : Set E), Solid K → 0∈K →
      g=TD.gauge s (M g) K z →
        |T (-s) (shift (lawFn s u c) g)| ≤ D*c ∧ ‖z‖ ≤ D*c := by
  obtain ⟨R,hR⟩ := (compact u 0 (T s 4)).isBounded.subset_closedBall 0
  let R' := max 1 R
  have hR' : 0<R' := zero_lt_one.trans_le (le_max_left _ _)
  have hb := hR.trans (Metric.closedBall_subset_closedBall (show R≤R' from le_max_right _ _))
  have hB := budget_pos hs hu hC
  have hV := Vmin_pos hu s
  have hZ : 0<vertexC s u R' := div_pos (by positivity) (mul_pos (gap_pos s) hV)
  let D := max (shiftC s u) (vertexC s u R')*budget s u C
  have hD : 0<D := mul_pos (hZ.trans_le (le_max_right _ _)) hB
  have hw : Tendsto (fun c : ℝ => budget s u C*c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0)
      from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (budget s u C)
  have h₁ := ((hw.div_const (V₀ u*T s 1)).const_mul 2).div_const (sep s)
  have h₂ := hw.const_mul (shiftC s u)
  rw [zero_div,mul_zero,zero_div] at h₁
  rw [mul_zero] at h₂

  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,hw.eventually (eventually_lt_nhds
    (show 0<Vmin u s/8 by positivity)),mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds zero_lt_one),
    h₁.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)),
    h₂.eventually (eventually_lt_nhds zero_lt_one)] with c hc hd ht ha hb'
  intro g hg he z K hK h₀ hG
  have hp := (show 0<c from hc).le
  obtain ⟨A,B,h⟩ := two_levels hs hu hp (le_of_lt ht) (lt_trans hd (by linarith only [hV]))
    hg he hK h₀ hG
  obtain ⟨hτ,hfit⟩ := h.solve_fit hu (Real.exp_pos _) hK (le_of_lt ha) (le_of_lt hb')
  have hz := h.vertex hu (Real.exp_pos _) hK (le_of_lt hd) hR' hb hfit
  unfold D
  rw [mul_assoc]
  exact ⟨hτ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hB.le hp)),
    hz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hB.le hp))⟩

end Planar.LB
