import LQCore
import LQMove
import LJOscillation

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise NNReal
namespace Planar.LQ
open Dimension

variable {n : ℕ} {r R t s u v a b c D ε ρ : ℝ}
  {A C : Set (Space n)} {x y z w : Space n} {X F : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0}

def shrink (t : ℝ) (x : Space n) := (1-t) • x

theorem shrink_c (t : ℝ) : Continuous (shrink t : Space n → Space n) := by unfold shrink; fun_prop

theorem shrink_in (hz : 0∈S.carrier) (hx : x∈S.carrier) (ht : t∈Icc (0:ℝ) 1) :
    shrink t x ∈ S.carrier := by
  simpa only [shrink,smul_zero,add_zero] using blend_mem ht hx hz

theorem shrink_bound (hz : 0∈S.carrier) (ht : 0≤t) (ht' : t≤1/2)
    {G : Space n → ℝ} (hi : Integrable G (μ S)) (hn : ∀ x∈S.carrier, 0≤G x) :
    (∫ x, G (shrink t x) ∂μ S) ≤ (1+2*2^n*t)*(∫ x, G x ∂μ S) := by
  have hm : (μ S).map (shrink t) ≤ ENNReal.ofReal (((1-t)^n)⁻¹) • μ S := by
    rw [Measure.le_iff]
    intro T hT
    rw [Measure.map_apply (shrink_c _).measurable hT,Measure.smul_apply,smul_eq_mul]
    simpa only [shrink,smul_zero,add_zero] using section_bound (S:=S)
      (t:=t) ⟨ht,by linarith⟩ (by linarith) hz hT
  have hj := hi.smul_measure (c:=ENNReal.ofReal (((1-t)^n)⁻¹)) ENNReal.ofReal_ne_top

  rw [← integral_map (shrink_c t).measurable.aemeasurable (hj.mono_measure hm).1]
  refine (integral_mono_measure hm (Measure.ae_smul_measure (unit_nn hn) _) hj).trans ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr
    (pow_nonneg (by linarith : 0≤1-t) _)),smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (left_factor ht ht' n)
    (integral_nonneg_of_ae (unit_nn hn))

theorem cut_in (hA : MeasurableSet A) : Integrable (A.indicator (fun _ => (1:ℝ))) (μ S) :=
  (integrable_const _).indicator hA

theorem outside_mass (S : Base n) (hA : MeasurableSet A) :
    volume.real S.carrier*(1-∫ x, A.indicator (fun _ => (1:ℝ)) x ∂μ S) =
    volume.real (S.carrier \ A) := by
  rw [mul_sub,mul_one,normalized,integral_indicator hA,
    setIntegral_const,smul_eq_mul,mul_one,Measure.real_def (volume.restrict S.carrier) A,Measure.restrict_apply hA,inter_comm,
    ← Measure.real_def]
  exact sub_eq_of_eq_add' (measureReal_inter_add_diff hA S.cp.measure_lt_top.ne).symm

end Planar.LQ
