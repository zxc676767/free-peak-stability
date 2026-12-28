import KNResult
import KRResult
import KMHeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β η m : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

local instance : SFinite pos := by unfold pos; infer_instance

theorem height_bound (hγ : 0<γ) (hg : Law 0 g) (hm : M g = cmpPeak γ η)
    (hF : PR.Solid F) (h₀ : 0∈F) (hG : g=TD.gauge 0 (M g) F (γ • z)) :
    Integrable (H γ η z F) volume ∧
    (∫ x, H γ η z F x) * (γ*M g) ≤ tv (lawFn 0 γ) g := by
  obtain ⟨hi,hv⟩ := loss_height hγ hg hm hF h₀ hG
  have he := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  simp only [Function.uncurry] at he
  exact ⟨hi.integral_prod_right,by unfold H;rw [he];exact hv⟩

theorem height_fit {C : ℝ} (hC : 0<C) :
    ∃ D>0, ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ (g : E → ℝ), Law 0 g →
      BL.mean g=Center.mu 3 0 → tv (lawFn 0 γ) g ≤ C*γ →
      ∃ (η : ℝ) (z : E) (F : Set E), |η|≤D ∧ ‖z‖≤D ∧ PR.Solid F ∧ 0∈F ∧
        M g=cmpPeak γ η ∧ g=TD.gauge 0 (M g) F (γ • z) ∧
        Integrable (H γ η z F) volume ∧
        (∫ x, H γ η z F x) * (γ*M g) ≤ tv (lawFn 0 γ) g := by
  obtain ⟨A,hA,ha⟩ := KN.peak_vertex hC
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,self_mem_nhdsWithin] with γ hγ hp
  intro g hg he hv
  have ht : 0<γ := hp
  have hf := (normalized (by norm_num : 0<1+3*(0:ℝ)) ht.le).1
  obtain ⟨hl,w,F,hF,h₀,_,hG,hw⟩ := hγ g hg he hv
  let α := (Real.log (M g)-Real.log (M (lawFn 0 γ)))/γ
  have hm : M g=cmpPeak γ α := by
    rw [cmpPeak,show γ*α=Real.log (M g)-Real.log (M (lawFn 0 γ))
      from mul_div_cancel₀ _ ht.ne',Real.exp_sub,Real.exp_log hg.M_eq.1,
      Real.exp_log hf.M_eq.1,mul_div_cancel₀ _ hf.M_eq.1.ne']
  let z := γ⁻¹ • w
  have hh : w=γ • z := (smul_inv_smul₀ ht.ne' w).symm
  rw [hh] at hG
  refine ⟨α,z,F,?_,?_,hF,h₀,hm,hG,height_bound ht hg hm hF h₀ hG⟩
  · unfold α
    rw [abs_div,abs_of_pos ht]
    exact (div_le_iff₀ ht).mpr hl
  rw [hh,norm_smul,Real.norm_of_nonneg ht.le,mul_comm γ] at hw
  exact le_of_mul_le_mul_right hw ht

end Planar.JW.Patch
