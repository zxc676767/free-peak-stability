import Z8GLayer
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)

theorem mass_upper (hi : Integrable U μ) (hp : 0 < p) (hr : 0 < r)
    (he : ∀ z : ℝ, 0 ≤ z → tail μ U z ≤ p*Real.exp (-r*z/p)) :
    r * mass μ U ≤ p^2 := by
  have hn : -r/p < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hr) hp
  have h := integral_mono_ae (mass_layer hi).1.integrable
    ((integrableOn_exp_mul_Ioi hn 0).integrable.const_mul p) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      simpa only [div_mul_eq_mul_div] using he z hz.le)
  rw [(mass_layer hi).2,integral_const_mul,integral_exp_mul_Ioi hn,mul_zero,
    Real.exp_zero] at h
  field_simp at h
  rw [le_div_iff₀ hr] at h
  linarith only [h]

theorem mass_lower (hi : Integrable U μ) (hq : 0 < q) (hq' : q < 1)
    (hr : 0 < r)
    (he : ∀ z : ℝ, 0 ≤ z → 1-q*Real.exp (r*z/q) ≤ tail μ U z) :
    q*(-Real.log q-(1-q)) ≤ r*mass μ U := by
  let t := q*(-Real.log q)/r
  have ht : 0 < t := div_pos (mul_pos hq (neg_pos.mpr (Real.log_neg hq hq'))) hr
  have h₁ : Continuous (fun z => 1-q*Real.exp (r*z/q)) := by fun_prop
  let F := fun z => z - q^2/r*Real.exp (r*z/q)
  have hd (z : ℝ) : HasDerivAt F (1-q*Real.exp (r*z/q)) z := by
    have h := hasDerivAt_id' z
    convert h.sub ((((h.const_mul r).div_const q).exp).const_mul (q^2/r)) using 1
    field_simp
    ring
  have h₂ : (∫ z in Ioc 0 t, 1-q*Real.exp (r*z/q)) = q*(-Real.log q-(1-q))/r := by
    rw [←intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
        (h₁.intervalIntegrable _ _)]
    dsimp only [F]
    rw [show r*t/q = -Real.log q by unfold t;field_simp;ring, Real.exp_neg,
      Real.exp_log hq,mul_zero,zero_div,Real.exp_zero]
    unfold t
    field_simp
    ring
  have h₃ : (∫ z in Ioc 0 t, 1-q*Real.exp (r*z/q)) ≤ ∫ z in I, tail μ U z := by
    have hh := (mass_layer hi).1
    have h₄ := hh.mono_set (Ioc_subset_Ioi_self (a:=(0:ℝ)) (b:=t))
    refine le_trans ?_ (setIntegral_mono_set hh
      (Eventually.of_forall (fun _ => measureReal_nonneg)) (Eventually.of_forall (Ioc_subset_Ioi_self (a:=(0:ℝ)) (b:=t))))
    exact setIntegral_mono_on (h₁.integrableOn_Icc.mono_set Ioc_subset_Icc_self) h₄
      measurableSet_Ioc (fun z hz => he z hz.1.le)
  rw [h₂,(mass_layer hi).2,div_le_iff₀ hr] at h₃
  linarith only [h₃]

end Planar.Z8G