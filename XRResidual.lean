import XRPrice
import XRMeas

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

def resid (s : ℝ) (m : ℝ → ℝ) (A : Set KG.E) (γ η : ℝ) (z : E) (F : Set E) (t : ℝ) :=
  loss s (m t) A γ η z F t

def bill (s : ℝ) (m : ℝ → ℝ) (A : Set KG.E) (γ η : ℝ) (z : E) (F : Set E) (x : E) :=
  ∫ t, resid s m A γ η z F t x ∂pos

theorem bill_nn (hm : Shadow s c p m) (hg : 0<γ) (A : Set KG.E) (η : ℝ) (z : E)
    (F : Set E) (x : E) : 0 ≤ bill s m A γ η z F x := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact (loss_bounds hg (hm.bound t) s η z F A ht x).1

theorem resid_int (hm : Shadow s c p m) (hc : c ∈ Ioo (-1:ℝ) 1) (hg : 0<γ)
    (hA : IsCompact A) (hF : IsCompact F)
    (hi : Integrable (Function.uncurry (loss s c A γ η z F)) (pos.prod volume)) :
    Integrable (Function.uncurry (resid s m A γ η z F)) (pos.prod volume) := by
  have hn : 0<1-|c| := sub_pos.mpr (abs_lt.mpr hc)
  refine (hi.const_mul (2/(1-|c|))).mono' (loss_meas hA hF hm.meas s γ η z).aestronglyMeasurable ?_
  have he : ∀ᵐ t ∂pos, 0 < t := ae_restrict_mem measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with q hq
  have hd (y : ℝ) : charge (m q.1) y ≤ (2/(1-|c|))*charge c y := by
    refine (charge_le (hm.bound _) _).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hn,charge]
    linarith only [(le_abs_self _).trans_eq (abs_mul c y)]
  dsimp only [Function.uncurry,resid]
  rw [Real.norm_of_nonneg (loss_bounds hg (hm.bound q.1) s η z F A hq q.2).1]
  unfold loss
  rw [mul_left_comm (2/(1-|c|))]
  exact mul_le_mul_of_nonneg_left (hd _) (mul_nonneg (pdf_nn s hq) (div_pos (T_pos s hq) hg).le)

theorem chart_int (hA : IsCompact A) (hF : IsCompact F) (hs : 0<1+2*s) (hg : 0<γ)
    (hm : Shadow s c p m) (hf : Continuous f) (η : ℝ) (z : E) (L r : ℝ) :
    Integrable (fun q : ℝ × ℝ => resid s m A γ η z F q.1 (r • f q.2))
      (pos.prod (volume.restrict (Icc (-L) L))) := by
  have hh := (loss_meas hA hF hm.meas s γ η z).comp
    (show Measurable (fun q : ℝ × ℝ => (q.1,r • f q.2)) by fun_prop)
  refine ((pdf_T_int hs).mul_prod (integrable_const (μ:=volume.restrict (Icc (-L) L))
    (2/γ))).mono' hh.aestronglyMeasurable ?_
  have he : ∀ᵐ t ∂pos, 0 < t := ae_restrict_mem measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with q hq
  obtain ⟨hn,hb⟩ := loss_bounds hg (hm.bound q.1) s η z F A hq (r • f q.2)
  rw [resid,Real.norm_of_nonneg hn,mul_comm]
  exact hb

end Planar.XR
