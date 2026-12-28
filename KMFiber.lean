import KMVertical

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

variable {η ρ α δ : ℝ} {z : E} {i j : Face}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance
local instance : SFinite pos := by unfold pos; infer_instance

def integralLoss (G : E → ℝ) (p : ℝ → E) (L r : ℝ) :=
  ∫ h in Icc (-L) L, G (r • p h)

set_option maxHeartbeats 900000 in
theorem one_bound (hF : IsCompact F) (hg : 0 < γ) (hp : Continuous p)
    (η : ℝ) (z : E) (hL : 0 ≤ L) (r : ℝ) :
    (∫ t, feeUp (fun t => diff F γ η z p L (r,t)) γ t ∂pos) ≤
      integralLoss (H γ η z F) p L r := by
  let μ := (volume : Measure ℝ).restrict (Icc (-L) L)
  letI : IsFiniteMeasure μ := by unfold μ; infer_instance
  let f := fun q : ℝ × ℝ => loss γ η z F q.1 (r • p q.2)
  have hm : Measurable f := (loss_meas hF hg η z).comp
    (show Measurable (fun q : ℝ × ℝ => (q.1,r • p q.2)) by fun_prop)
  have hi : Integrable (pdf 3) pos := pdf_int 3
  have hj : Integrable f (pos.prod μ) := by
    refine (hi.mul_prod (integrable_const (μ:=μ) (6/γ))).mono' hm.aestronglyMeasurable ?_
    have he : ∀ᵐ q ∂pos.prod μ, 0 < q.1 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      exact Eventually.of_forall fun _ => ht
    filter_upwards [he] with q hq
    obtain ⟨hn,hb⟩ := loss_bounds hg η z F hq (r • p q.2)
    unfold f
    rw [Real.norm_of_nonneg hn,mul_comm]
    exact hb
  have ha := (diff_meas hF hp hg.le z η L).comp
    (show Measurable (fun t : ℝ => (r,t)) by fun_prop)
  have hk := up_int (A:=fun t => diff F γ η z p L (r,t)) ha
    (fun _ => diff_bound _ _ _ _ _ hL _) hg
  refine (integral_mono_ae hk hj.integral_prod_left ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact gap_bound hF hg hp η z L r ht
  rw [← integral_prod _ hj,integral_prod_symm _ hj]
  rfl
end Planar.JW.Patch
