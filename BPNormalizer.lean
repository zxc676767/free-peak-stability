import BPULaw

/-! Normalization of the radial density and the two integral expressions for J. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

open Center

theorem U_mass (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    IntegrableOn (fun t => radial n s t * psi s t) (interval s) ∧
    (∫ t in interval s, radial n s t * psi s t) = 1 := by
  have hm : U_law n s univ = 1 := by
    rw [← U_law_eq hn hs,Measure.map_apply
      (show Measurable (fun x => T s (W n s x)) from
        (T_continuous s).measurable.comp (W_measurable n s)) MeasurableSet.univ,
      preimage_univ,measure_univ]
  rw [U_law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
  have hp : 0 ≤ᵐ[volume.restrict (interval s)] (fun t => radial n s t*psi s t) :=
    (ae_restrict_mem (interval_meas s)).mono fun _ ht =>
      mul_nonneg (radial_nn hs ht.1) (Real.exp_pos _).le
  have hM := ((radial_meas n s).mul (psi_meas s)).aestronglyMeasurable (μ:=volume.restrict (interval s))
  refine ⟨⟨hM,(hasFiniteIntegral_iff_ofReal hp).mpr (by rw [hm]; exact ENNReal.one_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hM,hm,ENNReal.toReal_one]

theorem J_integral (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    IntegrableOn (fun t => t^(n-1)*psi s t) (interval s) ∧
    moment n (T s) 0 = (n:ℝ) * ∫ t in interval s, t^(n-1)*psi s t := by
  obtain ⟨hi,he⟩ := U_mass hn hs
  have hc := (tilted_exact hs).1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [radial,mul_assoc] at hi he
  rw [integral_const_mul,integral_const_mul] at he
  refine ⟨?_, mul_left_cancel₀ hc.ne' ?_⟩
  · apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') _).mp
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hn'.ne') _).mp hi
  · rw [ref_mass hs,mul_left_comm,he]

theorem U_density (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (cube n).map (fun x => T s (W n s x)) =
      (volume.restrict (interval s)).withDensity (fun t =>
        ENNReal.ofReal ((n:ℝ) / moment n (T s) 0 * t^(n-1) * psi s t)) := by
  rw [U_law_eq hn hs,U_law,div_eq_mul_inv,
    ← eq_inv_of_mul_eq_one_left (ref_mass hs)]
  rfl

end Planar.BP

