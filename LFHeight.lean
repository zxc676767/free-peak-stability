import LFExact
import LDProb

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def profile (s c u γ η : ℝ) (z : E) (F : Set E) (x : E) :=
  ∫ t, loss s c u γ η z F t x ∂pos

theorem loss_meas (hF : IsCompact F) (s c u γ η : ℝ) (z : E) :
    Measurable (Function.uncurry (loss s c u γ η z F)) := by
  let A : Set (ℝ × E) := {q | γ • z + T s q.1 • q.2 ∈ model u γ η (T s q.1)}
  have ha : MeasurableSet A := (model_meas u γ η).preimage
    (show Measurable (fun q : ℝ × E => (T s q.1,γ • z + T s q.1 • q.2)) by
      have hm := (T_continuous s).measurable
      fun_prop)
  have hm : Measurable (fun q : ℝ × E =>
      (model u γ η (T s q.1)).indicator (fun _ => (1:ℝ)) (γ • z + T s q.1 • q.2)) :=
    (measurable_const.indicator ha)
  have hn : Measurable (fun q : ℝ × E => F.indicator (fun _ => (1:ℝ)) q.2) :=
    (measurable_const.indicator hF.measurableSet).comp measurable_snd
  have ht : Measurable (fun q : ℝ × E => T s q.1) := (T_continuous s).measurable.comp measurable_fst
  exact (((pdf_meas s).comp measurable_fst).mul (ht.div_const γ)).mul
    ((continuous_abs.measurable.comp (hm.sub hn)).sub (measurable_const.mul (hm.sub hn)))

theorem loss_bounds (hg : 0 < γ) (hc : c ∈ Icc (-1:ℝ) 1) (s u η : ℝ) (z : E) (F : Set E)
    (ht : 0 < t) (x : E) :
    0 ≤ loss s c u γ η z F t x ∧ loss s c u γ η z F t x ≤ (2/γ)*(pdf s t*T s t) := by
  have hu := mul_nonneg (pdf_nn s ht) (div_nonneg (T_pos s ht).le hg.le)
  refine ⟨mul_nonneg hu (charge_nn hc _),?_⟩
  unfold loss
  rw [show (2/γ)*(pdf s t*T s t) = pdf s t * (T s t/γ) * 2 by ring]
  refine mul_le_mul_of_nonneg_left ((charge_le hc _).trans ?_) hu
  simp only [indicator]
  split_ifs <;> norm_num

theorem profile_meas (hF : IsCompact F) (s c u γ η : ℝ) (z : E) :
    Measurable (profile s c u γ η z F) :=
  (loss_meas hF s c u γ η z).stronglyMeasurable.integral_prod_left'.measurable

theorem profile_bounds (hF : IsCompact F) (hs : 0 < 1+2*s) (hg : 0 < γ)
    (hc : c ∈ Icc (-1:ℝ) 1) (u η : ℝ) (z x : E) :
    0 ≤ profile s c u γ η z F x ∧
    profile s c u γ η z F x ≤ 2/γ*(FG.J 2 s 0 / FG.J 1 s 0) := by
  have hb : ∀ᵐ t ∂pos, 0 ≤ loss s c u γ η z F t x ∧
      loss s c u γ η z F t x ≤ (2/γ)*(pdf s t*T s t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact loss_bounds hg hc s u η z F ht x
  have hi := (pdf_T_int hs).const_mul (2/γ)
  have hm := (loss_meas hF s c u γ η z).comp (show Measurable (fun t : ℝ => (t,x)) by fun_prop)
  refine ⟨integral_nonneg_of_ae (hb.mono fun _ h => h.1),?_⟩
  have hh : Integrable (fun t => loss s c u γ η z F t x) pos := by
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hb] with t ht
    rw [Real.norm_of_nonneg ht.1]
    exact ht.2
  refine (integral_mono_ae hh hi (hb.mono fun _ h => h.2)).trans_eq ?_
  rw [integral_const_mul,pdf_T_mass]
end Planar.LB.Patch
