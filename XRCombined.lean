import XRBalance
import XRCharges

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

theorem total (h : Anchored S) (H : Fine S δ L) (M : Control S B η z)
    (hF : PR.Solid F) (h₀ : 0∈F) (hs : 0<1+2*s) (hg : 0<γ) (h₁ : γ≤1)
    (hc : c ∈ Ioo (-1:ℝ) 1) (hm : Shadow s c p m) (hB : 0<B) (hp : Prices S s c p)
    (hi : Integrable (Function.uncurry (loss s c A γ η z F)) (pos.prod volume)) :
    edges S p δ η z (tax s B L γ) + p*(S.width-2*η) - drift S B s γ ≤
      ∫ t, (∫ x, loss s c A γ η z F t x) ∂pos := by
  have hr := resid_int hm hc hg S.compact hF.compact hi
  have hj : Integrable (bill s m A γ η z F) := hr.integral_prod_right
  have he := pay h H M hF h₀ hs hg h₁ hm hB hp hj
  have ht := (integral_prod_symm _ hr).symm.trans (integral_prod _ hr)
  have hf : edges S p δ η z (tax s B L γ) ≤ ∫ t, (∫ x, resid s m A γ η z F t x) ∂pos :=
    he.trans_eq ht
  obtain ⟨ha,hv⟩ := hm.affine (S.width-2*η) ((volume.real F-1)/γ)
  have hk : Integrable (fun t => drift S B s γ*JW.pdf 0 t) pos := (JW.pdf_int 0).const_mul _
  have hu : Integrable (fun t => ∫ x, loss s c A γ η z F t x) pos := hi.integral_prod_left
  have hw : Integrable (fun t => ∫ x, resid s m A γ η z F t x) pos := hr.integral_prod_left
  have hd := integral_mono_ae (ha.sub hk) (hu.sub hw) (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht'
    exact balance h hF.compact hs (Ioo_subset_Icc_self hc) hm hg M.height z ht')
  have hpdf : (∫ t, JW.pdf 0 t ∂pos) = 1 := JW.pdf_mass 0
  rw [integral_sub' ha hk,integral_sub' hu hw,hv,integral_const_mul,hpdf,mul_one] at hd
  linarith only [hd,hf]

end Planar.XR
