import LFRows

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

variable {G : E → ℝ} {C : Set E} {J : ℝ → ℝ}

/-- The Jacobian is the product of the horizontal scale v and the
radial parameter. No assumption on the integrability of a boundary trace. -/
theorem fan (hi : Integrable G) (hn : ∀ x, 0 ≤ G x) (hm : MeasurableSet C)
    (hv : 0 < 1-δ)
    (hc : ∀ r ∈ Ioc (0:ℝ) 1, ∀ h ∈ Icc (-L) L, r • bottom δ h ∈ C)
    (hj : Integrable J unit)
    (hJ : ∀ r ∈ Ioc (0:ℝ) 1, J r ≤ r * ∫ h in Icc (-L) L, G (r • bottom δ h)) :
    (1-δ)*(∫ r, J r ∂unit) ≤ ∫ x in C, G x := by
  let v := 1-δ
  let f := fun q y => C.indicator G (flip false q y)
  have hnn (q y : ℝ) : 0 ≤ f q y := indicator_nonneg (fun x _ => hn x) _
  obtain ⟨hu,he⟩ := fubini false (hi.indicator hm)
  let w := fun q => ∫ y, f q y
  have hw : Integrable w := hu.integral_prod_left
  have hx : Integrable (fun r => w (v*r)) := hw.comp_smul hv.ne'
  have hv' : v * (∫ r, w (v*r)) = ∫ x in C, G x := by
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hv),smul_eq_mul,
      mul_inv_cancel_left₀ hv.ne',← integral_indicator hm]
    exact he
  rw [← hv']
  apply mul_le_mul_of_nonneg_left _ hv.le
  refine (integral_mono_ae hj hx.integrableOn ?_).trans
    (setIntegral_le_integral hx (Eventually.of_forall fun r => integral_nonneg (hnn _)))
  have hae := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hv.ne').ae hu.prod_right_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)),
    ae_restrict_of_ae hae] with r hr hf
  have hfy : Integrable (f (v*r)) := hf
  have hr' := hr.1
  have hfr : Integrable (fun h => f (v*r) (r*h)) := hfy.comp_smul hr'.ne'
  refine (hJ r hr).trans ?_
  have hh := setIntegral_le_integral (s:=Icc (-L) L) hfr
    (Eventually.of_forall fun h => hnn _ _)
  refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hh) hr'.le).trans_eq ?_
  · apply setIntegral_congr_fun measurableSet_Icc
    intro h hL
    have heq : flip false (v*r) (r*h) = r • bottom δ h := by
      rw [bottom,point_smul,mul_comm r (1-δ)]
      rfl
    dsimp only [f]
    rw [heq,indicator_of_mem (hc _ hr _ hL)]
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hr'),smul_eq_mul,
    mul_inv_cancel_left₀ hr'.ne']
end Planar.LB.Patch
