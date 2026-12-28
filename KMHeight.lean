import KMLoss

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

variable {η ρ α δ : ℝ} {z : E} {i j : Face}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance
local instance : SFinite pos := by unfold pos; infer_instance

def H (γ η : ℝ) (z : E) (F : Set E) (x : E) :=
  ∫ t, loss γ η z F t x ∂pos

theorem model_meas (hg : 0 < γ) (η : ℝ) :
    MeasurableSet {q : ℝ × E | q.2 ∈ model γ η q.1} := by
  have hf := (normalized (by norm_num : 0 < 1+3*(0:ℝ)) hg.le).1
  simp only [input_iff hg.le]
  exact measurableSet_le (by fun_prop) (hf.usc.measurable.comp measurable_snd)

theorem loss_meas (hF : IsCompact F) (hg : 0 < γ) (η : ℝ) (z : E) :
    Measurable (Function.uncurry (loss γ η z F)) := by
  let A : Set (ℝ × E) := {q | γ • z + q.1 • q.2 ∈ model γ η q.1}
  have ha : MeasurableSet A := (model_meas hg η).preimage
    (show Measurable (fun q : ℝ × E => (q.1,γ • z + q.1 • q.2)) by fun_prop)
  have hm : Measurable (fun q : ℝ × E =>
      (model γ η q.1).indicator (fun _ => (1:ℝ)) (γ • z + q.1 • q.2)) :=
    (measurable_const.indicator ha)
  have hn : Measurable (fun q : ℝ × E => F.indicator (fun _ => (1:ℝ)) q.2) :=
    (measurable_const.indicator hF.measurableSet).comp measurable_snd
  exact (show Measurable (fun q : ℝ × E => pdf 2 q.1 * (q.1/γ)) by unfold pdf;fun_prop).mul
    ((continuous_abs.measurable.comp (hm.sub hn)).sub (measurable_const.mul (hm.sub hn)))

theorem loss_bounds (hg : 0 < γ) (η : ℝ) (z : E) (F : Set E) (ht : 0 < t) (x : E) :
    0 ≤ loss γ η z F t x ∧ loss γ η z F t x ≤ (6/γ)*pdf 3 t := by
  have hu := mul_nonneg (pdf_nn 2 ht.le) (div_nonneg ht.le hg.le)
  refine ⟨mul_nonneg hu (charge_nn _),?_⟩
  unfold loss
  have hl : pdf 2 t * (t/γ) * 2 = 6/γ*pdf 3 t := by
    norm_num [pdf,Nat.factorial];ring
  rw [← hl]
  refine mul_le_mul_of_nonneg_left ((charge_le _).trans ?_) hu
  simp only [indicator]
  split_ifs <;> norm_num

theorem H_meas (hF : IsCompact F) (hg : 0 < γ) (η : ℝ) (z : E) :
    Measurable (H γ η z F) :=
  (loss_meas hF hg η z).stronglyMeasurable.integral_prod_left'.measurable

set_option maxHeartbeats 800000 in
theorem H_bounds (hF : IsCompact F) (hg : 0 < γ) (η : ℝ) (z : E) (x : E) :
    0 ≤ H γ η z F x ∧ H γ η z F x ≤ 6/γ := by
  have hb : ∀ᵐ t ∂pos, 0 ≤ loss γ η z F t x ∧ loss γ η z F t x ≤ (6/γ)*pdf 3 t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact loss_bounds hg η z F ht x
  have hi : Integrable (pdf 3) pos := pdf_int 3
  have hm : Measurable (fun t => loss γ η z F t x) :=
    (loss_meas hF hg η z).comp (measurable_id.prodMk measurable_const)
  refine ⟨integral_nonneg_of_ae (hb.mono fun _ h => h.1),?_⟩
  have hh : Integrable (fun t => loss γ η z F t x) pos := by
    refine (hi.const_mul (6/γ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hb] with t ht
    rw [Real.norm_of_nonneg ht.1]
    exact ht.2
  refine (integral_mono_ae hh (hi.const_mul (6/γ)) (hb.mono fun _ h => h.2)).trans_eq ?_
  rw [integral_const_mul,pos,pdf_mass,mul_one]
end Planar.JW.Patch
