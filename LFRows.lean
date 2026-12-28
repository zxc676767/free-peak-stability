import LFCharts

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

variable {G : E → ℝ} {C : Set E} {a b J : ℝ}

theorem rows (m : Bool) (hi : Integrable G) (hn : ∀ x, 0 ≤ G x) (hm : MeasurableSet C)
    (g : ℝ → ℝ → ℝ) (hg : ∀ q, MeasurePreserving (g q))
    (hc : ∀ q ∈ Icc a b, ∀ h ∈ Icc (-L) L, flip m q (g q h) ∈ C)
    (ha : a ≤ b) (hJ : ∀ q ∈ Icc a b, J ≤ ∫ h in Icc (-L) L, G (flip m q (g q h))) :
    (b-a)*J ≤ ∫ x in C, G x := by
  let f := fun q y => C.indicator G (flip m q y)
  have hnn (q y : ℝ) : 0 ≤ f q y := indicator_nonneg (fun x _ => hn x) _
  obtain ⟨hu,he⟩ := fubini m (hi.indicator hm)
  rw [← integral_indicator hm,← he]
  have h0 : IntegrableOn (fun _ : ℝ => J) (Icc a b) := integrableOn_const.mpr
    (Or.inr isCompact_Icc.measure_lt_top)
  have hval : (∫ _ : ℝ in Icc a b, J) = (b-a)*J := by
    rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ha),smul_eq_mul]
  rw [← hval]
  refine (integral_mono_ae h0 hu.integral_prod_left.integrableOn ?_).trans
    (setIntegral_le_integral hu.integral_prod_left
      (Eventually.of_forall fun q => integral_nonneg (hnn q)))
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hu.prod_right_ae] with q hq ht
  have hh : Integrable (f q) := ht
  have hw := ((hg q).integrable_comp hh.1).mpr hh
  have eq : (∫ h, f q (g q h)) = ∫ y, f q y := by
    have hx : AEStronglyMeasurable (f q) (volume.map (g q)) := (hg q).map_eq.symm ▸ hh.1
    rw [← integral_map (hg q).measurable.aemeasurable hx,(hg q).map_eq]
  refine (hJ q hq).trans ?_
  change _ ≤ ∫ y, f q y
  rw [← eq]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s:=Icc (-L) L) hw
    (Eventually.of_forall fun y => hnn _ _))
  refine setIntegral_congr_fun measurableSet_Icc fun h hh => ?_
  exact (indicator_of_mem (hc q hq h hh) G).symm

theorem reflect (z : ℝ) : MeasurePreserving (fun h : ℝ => z-h) :=
  (measurePreserving_add_left volume z).comp (Measure.measurePreserving_neg volume)
end Planar.LB.Patch
