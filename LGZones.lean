import LFCharts
import LBHelpers

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def select (u δ : ℝ) (x : E) : Face :=
  if x 0 < δ then (false,0)
  else if 1-δ < x 0 then (true,0)
  else if 2*x 1 < 1+(u-1)*x 0 then (false,1) else (true,1)

def zone (u δ : ℝ) (i : Face) := {x | select u δ x = i}

theorem zone_meas (u δ : ℝ) (i : Face) : MeasurableSet (zone u δ i) := by
  have h := (proj 0).measurable
  have k := (proj 1).measurable
  letI : MeasurableSpace Face := ⊤
  have hs : Measurable (select u δ) := by
    unfold select
    refine Measurable.ite (measurableSet_lt h measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const h) measurable_const ?_)
    exact Measurable.ite (measurableSet_lt (measurable_const.mul k)
      (measurable_const.add (measurable_const.mul h))) measurable_const measurable_const
  exact hs (show MeasurableSet[⊤] {i} from trivial)

theorem zone_disjoint (u δ : ℝ) : Pairwise (fun i j => Disjoint (zone u δ i) (zone u δ j)) :=
  fun _ _ hij => Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)

theorem Fine.low_zone (h : Fine u δ L) (hr : r ∈ Ioc (0:ℝ) 1) {y : ℝ} (hy : y ∈ Icc (-L) L) :
    r • bottom δ y ∈ zone u δ (false,0) := by
  have ht : r*y < δ :=
    ((mul_le_mul_of_nonneg_left hy.2 hr.1.le).trans
      (mul_le_of_le_one_left h.pos.le hr.2)).trans_lt (by linarith [h.bound,h.pos])
  simp [zone,bottom,point_smul,select,ht]

theorem Fine.top_zone (h : Fine u δ L) (x : ℝ) {y : ℝ} (hy : y ∈ Icc (-L) L) :
    top x y ∈ zone u δ (true,0) := by
  have h1 : ¬1-y < δ := by linarith [h.bound,h.small,hy.2]
  have h2 : 1-δ < 1-y := by linarith [h.bound,h.pos,hy.2]
  simp [zone,top,select,h1,h2]

theorem Fine.left_zone (h : Fine u δ L) {q y : ℝ} (hq : q ∈ Icc δ (1-δ)) (hy : y ∈ Icc (-L) L) :
    left q y ∈ zone u δ (false,1) := by
  have hv : 2*y < 1+(u-1)*q := by linarith [hy.2,h.span hq,h.bound,h.pos]
  simp [zone,select,left,not_lt.mpr hq.1,not_lt.mpr hq.2,hv]

theorem Fine.right_zone (h : Fine u δ L) {q y : ℝ} (hq : q ∈ Icc δ (1-δ)) (hy : y ∈ Icc (-L) L) :
    right u q y ∈ zone u δ (true,1) := by
  have hv : ¬ 2*(1+(u-1)*q-y) < 1+(u-1)*q := by linarith [hy.2,h.span hq,h.bound,h.pos]
  simp only [zone,select,right,mem_setOf_eq,fst,snd,if_neg (not_lt.mpr hq.1),
    if_neg (not_lt.mpr hq.2),if_neg hv]

theorem zones (u δ : ℝ) {G : E → ℝ} (hi : Integrable G) (hn : ∀ x, 0 ≤ G x) :
    ∑ i : Face, (∫ x in zone u δ i, G x) ≤ ∫ x, G x := by
  have he := integral_finset_sum (μ:=volume) Finset.univ
    (f:=fun i => (zone u δ i).indicator G) (fun i _ => hi.indicator (zone_meas u δ i))
  simp_rw [integral_indicator (zone_meas u δ _)] at he
  rw [← he]
  apply integral_mono (integrable_finset_sum _ fun i _ => hi.indicator (zone_meas u δ i)) hi
  intro x
  change (∑ i, (zone u δ i).indicator G x) ≤ G x
  by_cases h : ∃ i, x ∈ zone u δ i
  · obtain ⟨i,hx⟩ := h
    rw [Finset.sum_eq_single i,indicator_of_mem hx]
    · intro j _ hj
      exact indicator_of_not_mem (Set.disjoint_left.mp (zone_disjoint u δ (Ne.symm hj)) hx) _
    simp
  push_neg at h
  simpa [h] using hn x
end Planar.LB.Patch
