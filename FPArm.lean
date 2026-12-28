import FPAffine
import FHHinge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FP
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}

open CX

def residual (a y : ℝ) := min y a - (FH.base a + FH.slope a*y)
def penalty (a : ℝ) := ∫ y, |residual a y| ∂noise
def armDiff (R : ℝ → ℝ) (b u : ℝ) :=
  ∫ y in I, Real.exp (-y)*|R y-(b+u*y)|

theorem residual_int (a : ℝ) : Integrable (residual a) noise :=
  (FH.min_int a).sub ((integrable_const _).add (noise_first.const_mul _))

theorem penalty_le (ha : 0 ≤ a) : penalty a ≤ Real.exp (-a)*a^2 := by
  have ht := FH.hinge ha
  rw [penalty,noise_int,integral_Ici_eq_integral_Ioi]
  exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp ht

theorem norm_int (a : ℝ) : (∫ y, ‖residual a y‖ ∂noise) = penalty a := by
  simp only [Real.norm_eq_abs,penalty]

theorem penalty_strict (ha : 0 < a) : penalty a < Real.exp (-a)*a^2 := by
  have ht := FH.hinge_strict ha
  rw [penalty,noise_int,integral_Ici_eq_integral_Ioi]
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp ht

variable (h : Mix R α β A)
include h

theorem Mix.meas_prod :
    AEStronglyMeasurable (Function.uncurry (fun u => residual (A u)))
      ((volume.restrict I).prod noise) := by
  have hm : Measurable (fun z : ℝ × ℝ => A z.1) := h.meas.comp measurable_fst
  exact ((hm.min measurable_snd).sub ((FH.base_meas.comp hm).add
    ((FH.slope_meas.comp hm).mul measurable_snd))).aestronglyMeasurable.congr
      (Eventually.of_forall fun ⟨_,_⟩ => by simp [residual,min_comm])

theorem Mix.prod_int :
    Integrable (Function.uncurry (fun u => residual (A u)))
      ((volume.restrict I).prod noise) := by
  apply (integrable_prod_iff h.meas_prod).mpr
  constructor
  · filter_upwards with u
    exact residual_int (A u)
  refine h.cost.1.mono' h.meas_prod.norm.integral_prod_right' ?_
  filter_upwards with u
  change ‖∫ y, ‖residual (A u) y‖ ∂noise‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),norm_int]
  exact penalty_le (h.nn _)

theorem Mix.residual_eq (hy : 0 < y) :
    R y-(intercept α A + slope β A*y) = ∫ u in I, residual (A u) y := by
  simp only [residual]
  have hi : IntegrableOn (fun u => FH.base (A u) + FH.slope (A u)*y) I :=
    h.int_base.add (h.int_slope.mul_const y)
  rw [(h.rep y hy).2,integral_sub (h.rep y hy).1 hi,integral_add h.int_base
      (h.int_slope.mul_const y),integral_mul_const,intercept,slope]
  ring

theorem Mix.arm_le :
    armDiff R (intercept α A) (slope β A) ≤ ∫ u in I, penalty (A u) := by
  have hi := h.prod_int
  have hh : (∫ u in I, penalty (A u)) =
      ∫ y, ∫ u in I, |residual (A u) y| ∂volume ∂noise :=
    integral_integral_swap (f:=fun u y => |residual (A u) y|) hi.abs
  rw [hh,armDiff,I,← integral_Ici_eq_integral_Ioi,← noise_int]
  have he : (fun y => R y - (intercept α A + slope β A*y)) =ᵐ[noise]
      (fun y => ∫ u in I, residual (A u) y) := by
    have hn : ∀ᵐ y ∂noise, 0 < y := by
      rw [noise,← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ:=volume))]
      exact (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))
    filter_upwards [hn] with y hy
    exact h.residual_eq hy
  refine integral_mono_ae (hi.integral_prod_right.congr he.symm).abs hi.abs.integral_prod_right ?_
  filter_upwards [he] with y hy
  rw [hy,← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ:=volume.restrict I) (fun u => residual (A u) y)

end Planar.FP
