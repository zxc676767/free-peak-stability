import JDSeparate
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure Test (Ω : Type*) [MeasurableSpace Ω] where
  f : Ω → ℝ
  meas : Measurable f
  bd : ∀ x, |f x| ≤ 1

namespace Test
variable (l : Test Ω) (u v : Lp ℝ 1 μ)

theorem prod_int : Integrable (fun x => l.f x * u x) μ :=
  (L1.integrable_coeFn u).bdd_mul l.meas.aestronglyMeasurable
    ⟨1,fun x => by simpa using l.bd x⟩

def lin (μ : Measure Ω) : Lp ℝ 1 μ →ₗ[ℝ] ℝ where
  toFun u := ∫ x, l.f x * u x ∂μ
  map_add' u v := by
    rw [← integral_add (l.prod_int u) (l.prod_int v)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with x hx
    simp only [hx,Pi.add_apply,mul_add]
  map_smul' c u := by
    simp only [RingHom.id_apply,smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with x hx
    simp only [hx,Pi.smul_apply,smul_eq_mul]
    ring

theorem lin_le : |l.lin μ u| ≤ ‖u‖ := by
  change |∫ x, l.f x * u x ∂μ| ≤ _
  rw [← Real.norm_eq_abs,L1.norm_eq_integral_norm]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (l.prod_int u).norm (L1.integrable_coeFn u).norm fun x => ?_)
  rw [norm_mul]
  simpa using mul_le_mul_of_nonneg_right (l.bd x) (norm_nonneg (u x))

def eval (μ : Measure Ω) : Lp ℝ 1 μ →L[ℝ] ℝ :=
  (l.lin μ).mkContinuous 1 fun u => by simpa using l.lin_le u

theorem eval_eq : l.eval μ u = ∫ x, l.f x * u x ∂μ := rfl

theorem bound : |l.eval μ u| ≤ ‖u‖ := l.lin_le u

theorem le : l.eval μ u ≤ ‖u‖ := (le_abs_self _).trans (l.bound u)

end Test

variable (μ) [IsFiniteMeasure μ]

def forget : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ where
  toFun u := ((Lp.memLp u).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)).toLp _
  map_add' u v := by
    apply Lp.ext
    refine MemLp.coeFn_toLp _ |>.trans ((Lp.coeFn_add u v).trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    exact (MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm
  map_smul' c u := by
    apply Lp.ext
    refine MemLp.coeFn_toLp _ |>.trans ((Lp.coeFn_smul c u).trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    exact (MemLp.coeFn_toLp _).symm.const_smul c

theorem forget_ae (u : Lp ℝ 2 μ) : ⇑(forget μ u) =ᵐ[μ] u :=
  ((Lp.memLp u).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)).coeFn_toLp

def embed : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (forget μ).mkContinuous ((μ univ)^((1:ℝ)/1-1/2)).toReal <| by
    intro u
    rw [Lp.norm_def,eLpNorm_congr_ae (forget_ae μ u),Lp.norm_def,mul_comm,
      ← ENNReal.toReal_mul]
    apply ENNReal.toReal_mono
    · exact ENNReal.mul_ne_top (Lp.memLp u).2.ne
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (Lp.memLp u).1

end Planar.JD

