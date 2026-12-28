import OPCouple
import LJAverage
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}

open LJ

def region (S : Base n) := ENNReal.ofReal ((2:ℝ)^n) • μ S

theorem base_plan (S : Base n) : Plan (π₂ S) (region S) Prod.fst Prod.snd := by
  have he (t) : atTime (n:=n) Prod.fst Prod.snd t = blend t := by
    funext p
    simp only [atTime,line,blend,sub_smul,one_smul,smul_sub]
    abel
  refine ⟨fun t => by rw [he];exact blend_measurable _,?_⟩
  intro t ht
  rw [he]
  refine (map_bound ht).trans ?_
  rw [Measure.le_iff]
  intro T _
  simp only [region,Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (any_factor _ _)) (zero_le _)

theorem region_int (S : Base n) : ∀ᵐ x ∂region S, x∈interior S.carrier := by
  have h : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ frontier S.carrier := by
    rw [ae_iff]
    simpa using S.cv.addHaar_frontier volume
  apply Measure.ae_smul_measure
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem S.cp.measurableSet] with x hx h₁
  exact Classical.byContradiction (fun h₂ => hx ⟨subset_closure h₁,h₂⟩)

theorem region_const (S : Base n) {W : Space n → ℝ}
    (h : ∀ᵐ x ∂π₂ S, W x.1=W x.2) :
    ∃ c, ∀ᵐ x ∂volume.restrict S.carrier, W x=c := by
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
  refine ⟨W x,?_⟩
  have hu : (volume S.carrier)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr S.cp.measure_lt_top.ne
  exact (Measure.ae_smul_measure_iff hu).mp (hx.mono fun _ hy => Eq.symm hy)

end Planar.OP
