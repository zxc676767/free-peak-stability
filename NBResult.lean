import NBStrict
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
attribute [local instance] unit_prob
variable {s : ℝ} {F L : ℝ → ℝ} {A : ℝ → Set ℝ} {B : ℝ → Set (ℝ×ℝ)}

theorem separation_scalar {s : ℝ} (hs : 0<1+2*s) :
    ∃ u m h : ℝ, 1<u ∧ 0<m ∧ 0<h ∧ Prices s 0 u h ∧
      (∫ t, pdf s t * |1-T s t/m| ∂pos) < V₀ u * (u*h) := by
  letI := ν_prob hs
  obtain ⟨F,L,⟨⟨A,hf⟩,⟨B,hl⟩⟩,_⟩ := QData_exists hs
  obtain ⟨q,hq,he⟩ := median_cost hf
  have h0 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by norm_num
  have h0' : (0:ℝ) ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self h0
  have hp := HP.quantile_pos hf h0
  have hh := strict_tilt hs hf hl
  let u := L 0/F 0
  have hu : 1<u := (one_lt_div hp).mpr hh
  have hu' := lt_trans zero_lt_one hu
  let h := F 0/u
  have hl' : 0<h := div_pos hp hu'
  have e : u*h=F 0 := mul_div_cancel₀ _ hu'.ne'
  have e' : u^2*h=L 0 := by
    rw [sq,mul_assoc,e]
    exact div_mul_cancel₀ _ hp.ne'
  have eh : h≤F 0 := by nlinarith only [e,hu,hl']
  refine ⟨u,q/((1+2*s)/2),h,hu,div_pos hq (by linarith),hl',⟨?_,?_,?_⟩,?_⟩
  · exact ordinary_price hs hf h0' (by rw [neg_zero];linarith) (by linarith)
  · exact ordinary_price hs hf h0' (by rw [neg_zero];linarith) e.le
  · exact wall_price hs hf hl h0 (by rw [neg_zero,e']) (by linarith)
  rw [e,←ν_integral]
  have hm : (fun t => |1-T s t/(q/((1+2*s)/2))|) =
      fun t => |1-Z s t/q| := by
    ext t
    rw [div_div_eq_mul_div,Z,mul_comm (T s t)]
  rw [hm,he,V₀]
  nlinarith only [hu,hp]
end Planar.LB
