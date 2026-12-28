import LBControl

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

def rateC (u D : ℝ) := 1+2*D+|u-1| * D

theorem rateC_pos (u : ℝ) (hD : 0<D) : 0 < rateC u D := by unfold rateC; positivity

theorem bounded_of_norm (he : |η|≤D) (hz : ‖z‖≤D) : Bounded u (rateC u D) η z := by
  have hp := (norm_nonneg z).trans hz
  have hv (i : Fin 2) : |z i|≤D := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le z i).trans hz
  have hD : D ≤ rateC u D := by
    unfold rateC
    linarith only [mul_nonneg (abs_nonneg (u-1)) hp,hp]
  refine ⟨he.trans hD,?_⟩
  rintro ⟨q,j⟩
  have hx := abs_le.mp (hv 0)
  have hy := abs_le.mp (hv 1)
  have hw : |(u-1)*z 0| ≤ |u-1| * D := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv 0) (abs_nonneg _)
  rw [abs_le] at he hw
  cases q
  · simpa [rate,outer] using ((hv j).trans hD)
  fin_cases j <;> norm_num [rate,outer,rateC,abs_le]
  all_goals constructor <;> linarith

theorem time_cont (s : ℝ) : ContinuousAt (time s) 0 := by
  unfold time
  by_cases h : s=0
  · simp only [if_pos h]
    exact continuousAt_id
  simp only [if_neg h]
  fun_prop (disch := norm_num)

abbrev near := (𝓝[>] (0:ℝ)) ×ˢ (𝓝 (0:ℝ))

theorem thin (D : ℝ) {P : ℝ×ℝ → Prop} (h : ∀ᶠ q in near, P q) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ d, |d|≤D*γ → P (γ,d) := by
  obtain ⟨U,hU,V,hV,he⟩ := mem_prod_iff.mp h
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hV
  have ht := (show Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0)
    from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul D
  rw [mul_zero] at ht
  filter_upwards [hU,ht.eventually (eventually_lt_nhds hδ)] with γ hγ hs
  intro d hd
  exact he (show (γ,d) ∈ U ×ˢ V from ⟨hγ,hδ' (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hd.trans_lt hs)⟩)

end Planar.LB
