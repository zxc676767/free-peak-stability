import BPExponential

/-! The monotone density ratio and positive exponential moments without using a convex-order theorem. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

open Center
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem p₀_pos (hs : 0 < 1+(n:ℝ)*s) (hy : 0 < y) :
    0 < p (cube n) (W n s) y := by
  rw [p,tilt,(tilted_exact hs).2 y hy]
  exact mul_pos (Real.exp_pos _) (mul_pos (tilted_exact hs).1 (pow_pos (T_pos s hy) n))

theorem p₀_formula (hs : 0 < 1+(n:ℝ)*s) (hy : 0 < y) :
    p (cube n) (W n s) y = Real.exp (-y) * (T s y)^n / moment n (T s) 0 := by
  rw [p,tilt,(tilted_exact hs).2 y hy,div_eq_mul_inv,← eq_inv_of_mul_eq_one_left (ref_mass hs)]
  ring

theorem ratio_formula (hs : 0 < 1+(n:ℝ)*s) (ht : ∀ t > 0, tilt μ X t = (F t)^n)
    (hy : 0 < y) :
    p μ X y / p (cube n) (W n s) y = moment n (T s) 0 * (F y / T s y)^n := by
  rw [p₀_formula hs hy,p,ht y hy,div_pow]
  have hE := Real.exp_pos (-y)
  have hm := mass_pos (T_arc s) hs
  have hT := T_pos s hy
  field_simp
  ring

theorem ratio_antitone (hs : 0 < 1+(n:ℝ)*s) (h : Arc s F)
    (ht : ∀ t > 0, tilt μ X t = (F t)^n) :
    AntitoneOn (fun t => p μ X t / p (cube n) (W n s) t) (Ioi (0:ℝ)) := by
  intro x hx y hy hxy
  dsimp only
  rw [ratio_formula hs ht hx,ratio_formula hs ht hy]
  refine mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (h.pos _ hy).le (T_pos s hy).le) ?_ n)
    (mass_pos (T_arc s) hs).le
  rcases hxy.eq_or_lt with rfl|hlt
  · exact le_rfl
  rw [div_le_div_iff₀ (T_pos s hy) (T_pos s hx)]
  linarith only [h.ratio x y hx hlt]

theorem arc_exp [IsProbabilityMeasure μ] (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : Arc s F) (ht : ∀ t > 0, tilt μ X t = (F t)^n)
    (hx : Measurable X) (hu : 0 ≤ u) (hu' : u < min 1 (1+(n:ℝ)*s)) :
    Integrable (fun y => p μ X y * Real.exp (u*y)) := by
  let p₀ := p (cube n) (W n s)
  let r := p μ X 1 / p₀ 1
  have hp (y) : 0 ≤ p₀ y := p_nonneg _ _ _
  have hr : 0 ≤ r := div_nonneg (p_nonneg _ _ _) (hp 1)
  have hE : Measurable (fun y : ℝ => Real.exp (u*y)) := by fun_prop
  have hI : Integrable (fun y => p₀ y * Real.exp (u*y)) :=
    (weighted_iff (W_measurable n s) hE).mpr (Z₀_exp_int hn hs hu')
  refine (((p_int μ hx).mul_const (Real.exp u)).add (hI.const_mul r)).mono'
    ((p_meas μ hx).mul hE).aestronglyMeasurable ?_
  filter_upwards with y
  simp only [Pi.add_apply,Real.norm_of_nonneg
    (mul_nonneg (p_nonneg μ X y) (Real.exp_pos (u*y)).le)]
  rcases le_total y 1 with hy|hy
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hu hy)) (p_nonneg μ X y))
      (mul_nonneg hr (mul_nonneg (hp y) (Real.exp_pos _).le))
  have he : p μ X y / p₀ y ≤ r :=
    ratio_antitone hs h ht (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (zero_lt_one.trans_le hy)) hy
  rw [div_le_iff₀ (p₀_pos hs (zero_lt_one.trans_le hy))] at he
  refine le_add_of_nonneg_of_le (mul_nonneg (p_nonneg _ _ _) (Real.exp_pos _).le) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

end Planar.BP

