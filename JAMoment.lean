import JABase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


theorem integral_law (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x, f x ∂law b) = ∫ x in Ioi (0:ℝ), density b x * f x := by
  rw [law_eq hb,integral_withDensity_eq_integral_toReal_smul
    (density_meas b).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (density_pos hb hx).le,smul_eq_mul]

theorem raw (hb : 0 < b) (n : ℕ) :
    (∫ x, x^n ∂law b) = Real.Gamma (b+n) / Real.Gamma b := by
  rw [integral_law hb,Real.Gamma_eq_integral (show 0 < b + (n:ℝ) by positivity),←integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  dsimp only
  rw [density,show b+(n:ℝ)-1 = b-1+n by ring,Real.rpow_add hx,Real.rpow_natCast]
  ring

theorem raw_int (hb : 0 < b) (n : ℕ) : Integrable (fun x => x^n) (law b) := by
  by_contra h
  have he := raw hb n
  rw [integral_undef h] at he
  exact (show 0 < Real.Gamma (b+n)/Real.Gamma b by positivity).ne he

theorem moments (hb : 0 < b) : QP.Moments (law b) (fun x => x-b) b (2*b) := by
  have h₁ : Integrable (fun x => x) (law b) := by simpa using raw_int hb 1
  have h₂ := raw_int hb 2
  have h₃ := raw_int hb 3
  have h₀ := (Real.Gamma_pos_of_pos hb).ne'
  have m₁ : (∫ x, x ∂law b) = b := by
    simpa [Real.Gamma_add_one hb.ne',mul_div_cancel_right₀ _ h₀] using raw hb 1
  have m₂ : (∫ x, x^2 ∂law b) = (b+1)*b := by
    rw [raw hb,show b+((2:ℕ):ℝ) = b+1+1 by push_cast;ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one hb.ne']
    field_simp;ring
  have m₃ : (∫ x, x^3 ∂law b) = (b+2)*(b+1)*b := by
    rw [raw hb,show b+((3:ℕ):ℝ) = b+1+1+1 by push_cast;ring,
      Real.Gamma_add_one (by positivity),Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one hb.ne']
    field_simp;ring
  have e₂ : (fun x : ℝ => (x-b)^2) = fun x => x^2-(2*b)*x+b^2 := by ext;ring
  have e₃ : (fun x : ℝ => (x-b)^3) = fun x => x^3-(3*b)*x^2+(3*b^2)*x-b^3 := by ext;ring
  refine ⟨by fun_prop,h₁.sub (integrable_const _),?_,?_,?_,?_,?_⟩
  · rw [e₂]; exact (h₂.sub (h₁.const_mul _)).add (integrable_const _)
  · rw [e₃]; exact ((h₃.sub (h₂.const_mul _)).add (h₁.const_mul _)).sub (integrable_const _)
  · rw [integral_sub h₁ (integrable_const _),m₁];simp
  · erw [e₂,integral_add (h₂.sub (h₁.const_mul _)) (integrable_const _),
      integral_sub h₂ (h₁.const_mul _),integral_const_mul,m₂,m₁]
    simp;ring
  · erw [e₃,integral_sub ((h₃.sub (h₂.const_mul _)).add (h₁.const_mul _)) (integrable_const _),
      integral_add (h₃.sub (h₂.const_mul _)) (h₁.const_mul _),
      integral_sub h₃ (h₂.const_mul _),integral_const_mul,integral_const_mul,m₃,m₂,m₁]
    simp;ring

end Planar.JA
