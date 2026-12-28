import XRArea
import XRResidual

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XR
open Dimension ND Ref BP BL PR LB LB.Patch
variable {A : Set KG.E} {S : KG.Profile A}
  {s c u t γ η L r B D d β H ρ α δ v p : ℝ} {F : Set E}
  {z x : E} {f : ℝ → E} {m : ℝ → ℝ} {Q : ℝ → Set ℝ} {U V : ℝ → ℝ}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

theorem signed_slice (hA : IsCompact A) (hF : IsCompact F) (γ η : ℝ) (z : E)
    (s a b : ℝ) (ht : 0<t) :
    (∫ x, loss s a A γ η z F t x) - (∫ x, loss s b A γ η z F t x) =
    pdf s t * (T s t/γ) * ((b-a)*(((T s t)^2)⁻¹*volume.real (model A γ η (T s t))-
      volume.real F)) := by
  let D := model A γ η (T s t)
  let G := D.indicator (fun _ => (1:ℝ))
  let H := F.indicator (fun _ => (1:ℝ))
  have hD := compact_model hA γ η (T s t)
  have hi : Integrable G :=
    (integrable_indicator_iff hD.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr hD.measure_lt_top))
  have hj : Integrable H :=
    (integrable_indicator_iff hF.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr hF.measure_lt_top))
  have ht' := T_pos s ht
  have hk := (hi.comp_add_left (γ • z)).comp_smul ht'.ne'
  let f := fun x => G (γ • z+T s t • x)-H x
  have hf : Integrable f := hk.sub hj
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun x => G (γ • z+x)) (T s t) (hR:=ht'.le)
  rw [integral_add_left_eq_self,smul_eq_mul,show Module.finrank ℝ E=2 by simp [E,Space]] at h
  have he : (∫ x, f x) = ((T s t)^2)⁻¹*volume.real D-volume.real F := by
    unfold f
    rw [integral_sub hk hj,h]
    unfold G H
    rw [integral_indicator_const _ hD.measurableSet,integral_indicator_const _ hF.measurableSet,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  have hc (q : ℝ) : (∫ x, loss s q A γ η z F t x) =
      pdf s t * (T s t/γ) * ((∫ x, |f x|)-q*(∫ x, f x)) := by
    change (∫ x, pdf s t * (T s t/γ) * (|f x|-q*f x)) = _
    rw [integral_const_mul,integral_sub hf.abs (hf.const_mul _),integral_const_mul]
  rw [hc,hc,he]
  unfold D
  ring

def drift (S : KG.Profile A) (B s γ : ℝ) := (2*γ*(B^2+S.width*B))/FG.J 1 s 0

theorem balance (h : Anchored S) (hF : IsCompact F) (hs : 0<1+2*s)
    (hc : c∈Icc (-1:ℝ) 1) (hm : Shadow s c p m) (hg : 0<γ) (hη : |η|≤B)
    (z : E) (ht : 0<t) :
    pdf s t*((m t-c)*((S.width-2*η)-T s t*((volume.real F-1)/γ))) -
      drift S B s γ*JW.pdf 0 t ≤
    (∫ x, loss s c A γ η z F t x)-(∫ x, resid s m A γ η z F t x) := by
  have ht' := T_pos s ht
  have hj := J1_pos hs
  have he := area_error h hg hη ht'
  have hc' : |m t-c|≤2 := by
    rw [abs_le]
    constructor <;> linarith only [(hm.bound t).1,(hm.bound t).2,hc.1,hc.2]
  have hh := mul_le_mul hc' he (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hh
  have hh' := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 (Real.exp_pos (-t)).le
  rw [resid,signed_slice S.compact hF _ _ _ _ _ _ ht,show JW.pdf 0 t=Real.exp (-t)
    by simp [JW.pdf],drift,pdf]
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linear_combination ((FG.J 1 s 0)^2*γ*(T s t)^2)*hh'

end Planar.XR
