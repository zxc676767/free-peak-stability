import BETBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BET
open Dimension ND NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p : Space (m+2)}
  {F : Dir (m+2) → ℝ} {G : ℕ → Dir (m+2) → ℝ}
  {E k : ℝ} {S A B : ℕ → Set (Space (m+2))}

theorem excess_sq (hk : 0≤k) (x : ℝ) : k * excess k x ≤ x^2 := by
  rcases le_total |x| k with h|h
  · rw [excess,max_eq_right (sub_nonpos.mpr h),mul_zero]
    exact sq_nonneg _
  rw [excess,max_eq_left (sub_nonneg.mpr h),←sq_abs x,pow_two]
  exact mul_le_mul h (sub_le_self _ hk) (sub_nonneg.mpr h) (abs_nonneg _)

/-- The limiting weighted tail decays faster than the inverse cutoff. -/
theorem fast (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) :
    Tendsto (fun k : ℝ => k*tail K F k) atTop (𝓝 0) := by
  obtain ⟨R,hR,hm⟩ := OR.bound_power hk (fun _ => hk) (OQ.constant_near K)
    (Eventually.of_forall fun _ => hi)
  obtain ⟨_,hM⟩ := hm.exists
  change ∀ ω : Dir (m+2), power K ω ≤ R at hM
  let g (k : ℝ) := fun ω => k*(power K ω*excess k (F ω))
  have hu : Tendsto (fun k => ∫ ω, g k ω ∂σ (m+2)) atTop
      (𝓝 (∫ _ : Dir (m+2), (0:ℝ) ∂σ (m+2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => R * (F ω)^2)
      ?_ ?_ ((OR.sq_int (OQ.good_two hf)).const_mul R) ?_
    · exact Eventually.of_forall fun k =>
        ((power_mass (by omega) hk hi).1.1.mul
          (((show Continuous (excess k) by unfold excess;fun_prop).measurable.comp_aemeasurable
            hf.1.aemeasurable).aestronglyMeasurable)).const_mul k
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with k hk'
      filter_upwards with ω
      have hp : 0≤power K ω := pow_nonneg (ray hk hi (dir_nz ω)).1.le _
      have he : 0≤excess k (F ω) := le_max_right _ _
      simp only [g]
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hk' (mul_nonneg hp he)),mul_left_comm]
      exact mul_le_mul (hM ω) (excess_sq hk' _) (mul_nonneg hk' he) hR.le
    filter_upwards with ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |F ω|] with k hk'
    simp only [g]
    rw [excess,max_eq_right (sub_nonpos.mpr hk'),mul_zero,mul_zero]
  rw [integral_zero] at hu
  simpa only [tail,avg,OR.average,g,integral_const_mul,zero_div,mul_div_assoc] using
    hu.div_const ((m+2:ℕ):ℝ)

theorem tail_zero (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) : Tendsto (tail K F) atTop (𝓝 0) := by
  have ht := (fast hk hi hf).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk'
  rw [mul_comm k,mul_inv_cancel_right₀ hk'.ne']

end Planar.BET
