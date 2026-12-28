import BPBase
import CXCompare
import RefSum
import RefSquare

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}

theorem lift_square (hi : Integrable X μ) (h₂ : Integrable (fun x => X x^2) μ) :
    Integrable (fun z => Z X z ^ 2) (μ.prod noise) ∧
    (∫ z,Z X z ^ 2 ∂μ.prod noise) =
      (∫ x,X x ^ 2 ∂μ) + 2*(∫ x,X x ∂μ) + 2 := by
  have e : Z X = fun z => z.2 + X z.1 := by ext; exact add_comm _ _
  have hl := second_add hi noise_first h₂ (noise_int_nat 2)
  rw [e,hl.2,noise_nat,noise_mean]
  refine ⟨hl.1,?_⟩
  norm_num [Nat.factorial]
  ring

theorem lift_variance (hi : Integrable X μ) (h₂ : Integrable (fun x => X x^2) μ) :
    (∫ z,(Z X z - ∫ w,Z X w ∂μ.prod noise)^2 ∂μ.prod noise) =
    (∫ x,(X x - ∫ w,X w ∂μ)^2 ∂μ) + 1 := by
  rw [var_eq (Z_int hi) (lift_square hi h₂).1,var_eq hi h₂,
    Z_mean hi,(lift_square hi h₂).2]
  ring

theorem p_square (hx : Measurable X) (hi : Integrable X μ)
    (h₂ : Integrable (fun x => X x^2) μ) :
    (∫ t,p μ X t*t^2) = (∫ x,X x ^ 2 ∂μ) + 2*(∫ x,X x ∂μ) + 2 :=
  (CX.weighted hx (φ:=fun t => t^2) (by fun_prop) (lift_square hi h₂).1).trans
    (lift_square hi h₂).2

omit [IsProbabilityMeasure μ] in
theorem profile_moment (hn : ∀ᵐ x ∂μ, 0 ≤ X x)
    (ht : ∀ y > 0, tilt μ X y = (F y)^n / k) (j : ℕ) :
    (∫ t,p μ X t*t^j) = moment n F j / k := by
  rw [moment,← integral_div,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [ae_ne_real 0] with t ht'
  rcases lt_or_gt_of_ne ht' with e|e
  · rw [p_zero hn e,zero_mul,indicator_of_not_mem (show t ∉ Ioi (0:ℝ) from not_lt.mpr e.le)]
  rw [p,ht t e,indicator_of_mem (show t ∈ Ioi (0:ℝ) from e)]
  ring

theorem square_strict : StrictConvexOn ℝ univ (fun t : ℝ => t^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy u v hu hv he
  simp only [smul_eq_mul]
  have hh := mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  rw [show v = 1-u by linarith] at hh ⊢
  linarith only [hh]

end Planar.BL
