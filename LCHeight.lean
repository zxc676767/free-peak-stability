import LCPull

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

variable {p : ℝ} {K : Set E}

/-- Positive-height truncation after accounting for the shift of the
reference height and the exact two-dimensional Jacobian. -/
theorem loss_height (hc : c∈Icc (-1:ℝ) 1) (hs : 0<1+2*s) (hu : 0<u) (hγ : 0<γ)
    (hτ : τ = shift (lawFn s u γ) g) (hg : Law s g) (hp : p=Real.exp (-s*τ))
    (hK : Solid K) (h₀ : 0∈K) (hG : g=TD.gauge s (M g) K (γ • z)) :
    Integrable (Function.uncurry (loss s c u (p*γ) (T (-s) τ/γ) z (shell K 0 p))) (pos.prod volume) ∧
    (∫ t, (∫ x, loss s c u (p*γ) (T (-s) τ/γ) z (shell K 0 p) t x) ∂pos) * (γ*weight s p (M g)) ≤ tv (lawFn s u γ) g := by
  have hf := (normalized hs hu hγ.le).1
  have hp' : 0<p := hp.symm ▸ Real.exp_pos _
  have hm := hg.M_eq.1
  have hw' := weight_pos hs hp' hm
  have hi := (charged_int (c:=c) hm hf hg).1
  obtain ⟨hj,hw⟩ := charged_pos hc hm hf hg
  have hpos : ∀ᵐ t ∂pos, 0<t := ae_restrict_mem measurableSet_Ioi
  have he : (fun t => ∫ x, loss s c u (p*γ) (T (-s) τ/γ) z (shell K 0 p) t x) =ᵐ[pos] fun t =>
        (2*γ*weight s p (M g))⁻¹*(∫ x, charged c (M g) (lawFn s u γ) g (t,x)) :=
    hpos.mono fun _ ht => loss_integral hs hu hγ hτ hg hp hK h₀ hG ht
  constructor
  · apply (integrable_prod_iff (loss_input_meas s c u _ _ z (shell_solid hK hp').compact).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hpos,ae_restrict_of_ae hi.prod_right_ae] with t ht hi'
      change Integrable (loss s c u (p*γ) (T (-s) τ/γ) z (shell K 0 p) t)
      rw [loss_pull hs hu hγ hτ hg hp hK h₀ hG ht]
      have hu := ((measurePreserving_add_left volume (γ • z)).integrable_comp hi'.1).mpr hi'
      exact (hu.comp_smul (div_pos (T_pos s ht) hp').ne').const_mul _
    refine (hj.const_mul ((2*γ*weight s p (M g))⁻¹)).congr ?_
    filter_upwards [hpos,he] with t ht he'
    rw [← he']
    simp only [Function.uncurry,Real.norm_of_nonneg (loss_positive (s:=s) (u:=u) hc (mul_pos hp' hγ) (T (-s) τ/γ) z (shell K 0 p) ht _)]
  rw [integral_congr_ae he,integral_const_mul,mul_right_comm ((2*γ*weight s p (M g))⁻¹),
    show (2*γ*weight s p (M g))⁻¹*(γ*weight s p (M g))=1/2 by field_simp;ring]
  linarith only [hw]


end Planar.LB
