import LBBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

theorem charge_nn (hc : c ∈ Icc (-1:ℝ) 1) (x : ℝ) : 0≤charge c x := by
  have hw := mul_le_of_le_one_left (abs_nonneg x) (abs_le.mpr hc : |c|≤1)
  rw [charge,sub_nonneg]
  exact (le_abs_self _).trans ((abs_mul c x).trans_le hw)

theorem charge_le (hc : c ∈ Icc (-1:ℝ) 1) (x : ℝ) : charge c x ≤ 2*|x| := by
  have hw := mul_le_of_le_one_left (abs_nonneg x) (abs_le.mpr hc : |c|≤1)
  unfold charge
  linarith only [(neg_le_abs _).trans ((abs_mul c x).trans_le hw)]

theorem outer_lin (u : ℝ) (i : Face) (z q : E) (γ r : ℝ) :
    outer u i (γ • z + r • q) = γ*outer u i z+r*outer u i q := by
  rcases i with ⟨b,j⟩
  cases b <;> fin_cases j <;> simp [outer] <;> ring

theorem model_iff (u γ η : ℝ) (z q : E) (r t : ℝ) :
    γ • z + (r*t) • q ∈ model u γ η t ↔
      0 ≤ t-γ*η ∧ ∀ i, r*t*outer u i q ≤ t*base i+γ*rate u i η z := by
  have he : ∀ i, r*t*outer u i q ≤ t*base i+γ*rate u i η z ↔
      outer u i (γ • z+(r*t) • q) ≤ t*base i +
        γ*(if i.1 then ![-η,1-η] i.2 else 0) := by
    intro i
    rw [outer_lin,rate]
    constructor <;> intro h <;> linarith only [h]
  simp_rw [he]
  generalize γ • z + (r*t) • q = w
  simp only [model,slice,mem_setOf_eq,mem_Icc,Face,Prod.forall,Bool.forall_bool,
    Fin.forall_fin_succ]
  norm_num [base,outer,show Fin.succ (0:Fin 1) = 1 by rfl]
  intro _
  change _ ↔ ((0 ≤ w 0 ∧ 0 ≤ w 1) ∧ w 0 + γ * η ≤ t ∧ w 1 ≤ t+γ*(1-η)+(u-1)*w 0)
  constructor <;> intro h
  all_goals repeat' apply And.intro
  all_goals linarith

theorem proj (i : Fin 2) : Continuous (fun q : E => q i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

theorem model_meas (u γ η : ℝ) :
    MeasurableSet {q : ℝ×E | q.2∈model u γ η q.1} := by
  simp only [model,slice,mem_setOf_eq,mem_Icc,setOf_and]
  have ht (i : Fin 2) : Measurable (fun q : ℝ × E => q.2 i) :=
    ((proj i).comp continuous_snd).measurable
  refine MeasurableSet.inter (measurableSet_le measurable_const (by fun_prop))
    ((MeasurableSet.inter (measurableSet_le measurable_const (ht 0))
       (measurableSet_le (ht 0) (by fun_prop))).inter
      (MeasurableSet.inter (measurableSet_le measurable_const (ht 1))
       (measurableSet_le (ht 1) ?_)))
  exact Measurable.add (by fun_prop) (measurable_const.mul (ht 0))

end Planar.LB
