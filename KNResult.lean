import KNFit
import KNVertex

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KN
open Dimension ND Ref BP BL HG
variable {x y z w : JW.E} {s t p u v c d r A B C D R τ : ℝ}
  {f g : JW.E → ℝ} {K L : Set JW.E}

/-- Uniform estimates on every gauge representation, with no regularity or
normalization of its body beyond the stated geometric assumptions. -/
theorem control (hC : 0<C) :
    ∃ D>0, ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ (g : JW.E → ℝ), Law 0 g →
      tv (lawFn c) g ≤ C*c → ∀ (z : JW.E) (K : Set JW.E), PR.Solid K → 0∈K →
      g=TD.gauge 0 (M g) K z → |shift c g| ≤ D*c ∧ ‖z‖ ≤ D*c ∧
        ∃ u v, Two C c g K z u v ∧ 1/2≤scale K ∧ scale K≤2 ∧
          1/8≤1-(shift c g+u)/(shift c g+v) := by
  obtain ⟨R,hR,hb⟩ := bound_body
  have hB := budget_pos hC
  have hV := Vpos
  let D := max (10*budget C/V₀) (128*R*budget C/V₀)
  have hD : 0<D := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hw : Tendsto (fun c : ℝ => budget C*c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0)
      from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (budget C)
  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,floor_event,hw.eventually (eventually_lt_nhds
    (show 0<V₀/32 by positivity)),mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds zero_lt_one)]
      with c hc hm hs ht
  intro g hg he z K hK h₀ hG
  have hp := (show 0<c from hc).le
  obtain ⟨u,v,h⟩ := two_levels hp (le_of_lt ht) hm (le_of_lt hs) hg he hK h₀ hG
  obtain ⟨hτ,hfit⟩ := h.solve_fit (le_of_lt hs) hK
  have hz := h.vertex hK (le_of_lt hs) hR (hb _ h.lo) hfit.2.2
  refine ⟨hτ.trans ?_,hz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp),
    u,v,h,hfit⟩
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (show 10*budget C/V₀≤D from le_max_left _ _) hp)

/-- First-order log peak and vertex control for the genuine 3D family,
uniformly over *all* normalized gauges at a given linear TV scale. -/
theorem peak_vertex (hC : 0<C) :
    ∃ D>0, ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ (g : JW.E → ℝ), Law 0 g →
      BL.mean g=Center.mu 3 0 → tv (JW.lawFn 0 c) g ≤ C*c →
      |Real.log (M g)-Real.log (M (JW.lawFn 0 c))| ≤ D*c ∧
      ∃ z K, PR.Solid K ∧ 0∈K ∧ M g*volume.real K*moment 3 (T 0) 0=1 ∧
        g=TD.gauge 0 (M g) K z ∧ ‖z‖ ≤ D*c := by
  obtain ⟨D,hD,h⟩ := control hC
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with c hc
  intro g hg he ht
  obtain ⟨z,K,hK,h₀,hM,hG⟩ := (TD.gauges (by norm_num : 0<3)
    (s:=0) (by norm_num) hg.M_eq.1).mp ⟨hg,rfl,he⟩
  obtain ⟨hτ,hz,_⟩ := hc g hg ht z K hK h₀ hG
  exact ⟨hτ,z,K,hK,h₀,hM,hG,hz⟩

end Planar.KN
