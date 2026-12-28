import FSRateBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

variable {C : ℝ} {e q d h : ℕ → ℝ}

theorem rate_param (hs : 0 < 1+s) (hc : 0 ≤ C)
    (he : Tendsto e atTop (𝓝[>] 0))
    (h₁ : ∀ i, 0 ≤ q i ∧ q i+(1+s)*(d i)^2=(1+s)*e i ∧
      0 ≤ h i ∧ |h i-(1+s)*d i| ≤ C*q i) :
    Tendsto h atTop (𝓝 0) ∧
    Tendsto (fun i => ((h i/(1+s))^2-(d i)^2)/e i) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, |(h i/(1+s))^2 / e i| ≤ 2 := by
  have he' := he.mono_right nhdsWithin_le_nhds
  have he₀ : ∀ᶠ i in atTop, 0 < e i := he.eventually self_mem_nhdsWithin
  have hd (i : ℕ) : (d i)^2 ≤ e i := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [(h₁ i).1,(h₁ i).2.1]
  have hr : Tendsto (fun i => Real.sqrt (e i)) atTop (𝓝 0) := by
    simpa using he'.sqrt
  have ht : Tendsto d atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun i => abs_nonneg _) (fun i => by
        rw [Function.comp_apply,← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (hd i))
  let a (i : ℕ) := h i / (1+s)
  have ha (i : ℕ) : |a i - d i| ≤ C*e i := by
    have hq : q i ≤ (1+s)*e i := by
      linarith only [(h₁ i).2.1,mul_nonneg hs.le (sq_nonneg (d i))]
    have h' := (h₁ i).2.2.2.trans (mul_le_mul_of_nonneg_left hq hc)
    rw [show a i - d i = (h i-(1+s)*d i)/(1+s) by unfold a; field_simp,
      abs_div,abs_of_pos hs,div_le_iff₀ hs]
    linarith only [h']
  have hat : Tendsto (fun i => a i - d i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have ht' := he'.const_mul C
    rw [mul_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => abs_nonneg _) ha
  have ha₀ : Tendsto a atTop (𝓝 0) := by
    simpa [Pi.add_def] using hat.add ht
  have h₀ : Tendsto h atTop (𝓝 0) := by
    have hs' := ha₀.mul_const (1+s)
    rw [zero_mul] at hs'
    exact hs'.congr (fun i => div_mul_cancel₀ _ hs.ne')
  have hmul : ∀ᶠ i in atTop, |(a i - d i)/e i| ≤ C := by
    filter_upwards [he₀] with i hi
    rw [abs_div,abs_of_pos hi,div_le_iff₀ hi]
    exact ha i
  have hx : Tendsto (fun i => ((a i)^2 - (d i)^2)/e i) atTop (𝓝 0) := by
    have hsum := ha₀.add ht
    rw [zero_add] at hsum
    refine (times_small hmul hsum).congr ?_
    intro i
    ring
  refine ⟨h₀,hx,?_⟩
  filter_upwards [he₀,hx.eventually (eventually_lt_nhds one_pos)] with i hi hi'
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hi.le),div_le_iff₀ hi]
  linarith only [(div_lt_iff₀ hi).mp hi',hd i]

end Planar.FS
