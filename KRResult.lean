import KRPull

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β η m : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

/-- The positive-height part of the tilted total variation formula. The
missing negative-height range has nonnegative tilted cost. -/
theorem loss_height (hγ : 0<γ) (hg : Law 0 g) (hm : M g = cmpPeak γ η)
    (hF : PR.Solid F) (h₀ : 0∈F) (hG : g=TD.gauge 0 (M g) F (γ • z)) :
    Integrable (Function.uncurry (loss γ η z F)) (pos.prod volume) ∧
    (∫ t, (∫ x, loss γ η z F t x) ∂pos) * (γ*M g) ≤ tv (lawFn 0 γ) g := by
  have hf := (normalized (by norm_num : 0<1+3*(0:ℝ)) hγ.le).1
  have hp := hg.M_eq.1
  have hi := (charged_int hp hf hg).1
  obtain ⟨hj,hw⟩ := charged_pos hp hf hg
  have hpos : ∀ᵐ t ∂pos, 0<t := ae_restrict_mem measurableSet_Ioi
  have he : (fun t => ∫ x, loss γ η z F t x) =ᵐ[pos] fun t =>
        (2*γ*M g)⁻¹*(∫ x, charged (M g) (lawFn 0 γ) g (t,x)) :=
    hpos.mono fun _ ht => loss_integral hγ hg hm hF h₀ hG ht
  constructor
  · apply (integrable_prod_iff (loss_input_meas hγ.le hF.compact z η).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hpos,ae_restrict_of_ae hi.prod_right_ae] with t ht hi'
      change Integrable (loss γ η z F t)
      rw [loss_pull hγ hg hm hF h₀ hG ht]
      have hu := ((measurePreserving_add_left volume (γ • z)).integrable_comp hi'.1).mpr hi'
      exact (hu.comp_smul ht.ne').const_mul _
    refine (hj.const_mul ((2*γ*M g)⁻¹)).congr ?_
    filter_upwards [hpos,he] with t ht he'
    rw [← he']
    simp only [Function.uncurry,Real.norm_of_nonneg (loss_positive hγ η z F ht _)]
  rw [integral_congr_ae he,integral_const_mul,mul_right_comm ((2*γ*M g)⁻¹),
    show (2*γ*M g)⁻¹*(γ*M g)=1/2 by field_simp;ring]
  linarith only [hw]

end Planar.JW.Patch
