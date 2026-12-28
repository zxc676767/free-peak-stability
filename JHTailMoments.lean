import JHTail
import JHNormalBelow

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem H_tail_norm (ha : 0 < a) : TG.H (-a) = TG.G (-a)*(a⁻¹*j a 0) := by
  simpa only [TG.H,j,pow_zero,one_mul,mul_one] using tail_change ha (fun _ => 1)

theorem j_pos (ha : 0 < a) : 0 < j a 0 := by
  have hp := H_pos (-a)
  rw [H_tail_norm ha,mul_pos_iff_of_pos_left (TG.G_pos _),
    mul_pos_iff_of_pos_left (inv_pos.mpr ha)] at hp
  exact hp

theorem tail_cond (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ x, f (a*(-a-x)) ∂normalBelow (-a)) =
      (∫ u in Ioi (0:ℝ), q a u*f u) / j a 0 := by
  rw [normalBelow_int,tail_change ha f,H_tail_norm ha]
  field_simp [(TG.G_pos (-a)).ne',(j_pos ha).ne']
  ring

theorem tail_moments (k : ℕ) : Tendsto
    (fun a => ∫ x, (a*(-a-x))^k ∂normalBelow (-a)) atTop (𝓝 (k.factorial:ℝ)) := by
  have ht := (j_limit k).div (j_limit 0) (by positivity)
  simp only [Nat.factorial_zero,Nat.cast_one,div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact (tail_cond ha (fun x => x^k)).symm

theorem normalBelow_pow (t : ℝ) (k : ℕ) : Integrable (fun x => x^k) (normalBelow t) := by
  refine (QE.normal_pow_int k).restrict.smul_measure (ENNReal.inv_ne_top.mpr ?_)
  refine ne_of_apply_ne ENNReal.toReal ?_
  rw [ENNReal.toReal_zero,← Measure.real,QE.normal_cdf]
  exact (phi_pos _).ne'

theorem tail_variance (a : ℝ) :
    (∫ x, (a*(-a-x))^2 ∂normalBelow (-a)) - (∫ x, a*(-a-x) ∂normalBelow (-a))^2 =
    a^2*w (-a) := by
  have h₁ : Integrable (fun x => x) (normalBelow (-a)) := by simpa using normalBelow_pow (-a) 1
  have h₂ := normalBelow_pow (-a) 2
  have hi := h₁.const_mul (2*a)
  have he : (fun x => (a*(-a-x))^2) = fun x => a^2 * (x^2 + 2*a*x + a^2) := by ext x; ring
  rw [he,integral_const_mul,integral_const_mul,integral_sub (integrable_const _) h₁,
    integral_const,measureReal_univ_eq_one,one_smul]
  erw [integral_add (h₂.add hi) (integrable_const _),integral_add h₂ hi,integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul,← normalBelow_var]
  ring

theorem w_asymptotic : Tendsto (fun a => a^2 * w (-a)) atTop (𝓝 1) := by
  have ht := (tail_moments 2).sub ((tail_moments 1).pow 2)
  norm_num [Nat.factorial] at ht
  exact ht.congr (fun a => tail_variance a)

theorem w_bot : Tendsto w atBot (𝓝 0) := by
  have hm := (w_asymptotic.mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2)).comp tendsto_neg_atBot_atTop
  norm_num at hm
  apply hm.congr'
  filter_upwards [eventually_lt_atBot 0] with a ha
  simp only [Function.comp_apply,neg_neg,neg_sq,inv_pow]
  field_simp [ha.ne]

end Planar.JH
