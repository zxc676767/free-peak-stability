import OPResolution
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}

open LU
variable {F : ℕ → Space (m+2) → ℝ} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w : ℕ → Space (m+2)} {z : Space (m+2)}
  {K : Set (Space (m+2))} {C : ℕ → Set (Space (m+2))}
  {g : NJ.Dir (m+2) → ℝ}

variable {x b d : ℝ}


theorem cap_le_high (h : Roots n s u v) (hy : 0<y) :
    cap s u v y≤BP.high s (T s v) y := by
  have h₁ := T_pos s h.lo
  have h₂ := T_pos s (h.lo.trans h.hi)
  have h₃ := T_pos s hy
  have hd := sub_pos.mpr (T_strict s h.hi)
  unfold cap BP.high
  split
  · rw [div_le_iff₀ h₁]
    nlinarith only [mul_nonneg h₃.le hd.le,mul_nonneg h₃.le h₁.le,sq_nonneg (T s u)]
  split
  · rw [div_le_iff₀ h₂]
    nlinarith only [mul_nonneg h₂.le hd.le,mul_nonneg h₃.le h₁.le,sq_nonneg (T s v)]
  rw [div_le_iff₀ h₃]
  next _ hh =>
    have he := sub_nonneg.mpr ((T_strict s).monotone (le_of_not_gt hh))
    nlinarith only [mul_nonneg h₁.le he,sq_nonneg (T s y)]

theorem full_integrable (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) :
    IntegrableOn (full m s u v) (Ioi 0) := by
  let B := BP.high s (T s v)
  have hv := T_pos s (h.lo.trans h.hi)
  have hb := BP.high_arc s hv.le
  let L := ((m+2:ℕ):ℝ)*target (m+2) s^(m+1)*amplitude m s u v
  have hL : 0<L := by
    have := target_pos hs
    have := amplitude_pos hs h
    unfold L
    positivity
  have hi := (delta_int hs hb (hb.mul (show (0:ℝ)<2 by norm_num)) u v).const_mul L
  refine hi.mono' (full_measurable _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (full_nn hs h hy)]
  have h₁ : 0<T s y := T_pos s hy
  have h₂ : T s y≤B y := le_add_of_nonneg_right hv.le
  have hp : 0<B y := h₁.trans_le h₂
  have hu : T s y^(m+1)*cap s u v y≤B y^(m+2) := by
    rw [pow_succ (B y)]
    exact mul_le_mul (pow_le_pow_left₀ h₁.le h₂ _) (cap_le_high h hy)
      (cap_nn h hy) (by positivity)
  have hq : 2≤(2:ℝ)^(m+2) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
  have hd : Real.exp (-y)*(T s y^(m+1)*cap s u v y) ≤
      |diff (m+2) B (fun y => 2*B y) y| := by
    refine le_trans ?_ (le_abs_self _)
    unfold diff
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hq' := mul_le_mul_of_nonneg_right hq (show 0≤B y^(m+2) by positivity)
    exact hu.trans (by linarith only [hq'])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd (abs_nonneg (q u v y))) hL.le)
  unfold full conversion L
  rw [show m+2-1=m+1 by omega,mul_pow]
  exact le_of_eq (by ring)

theorem full_mass_pos (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) :
    0<(∫ y in Ioi (0:ℝ), full m s u v y) := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => full_nn hs h hy)
    (full_integrable hs h)).mpr ?_
  exact ((Measure.measure_Ioo_pos volume).mpr h.hi).trans_le (measure_mono fun y hy =>
    ⟨(show 0<full m s u v y by rw [full_middle h hy];exact window_positive hs h hy).ne',
      h.lo.trans hy.1⟩)

end Planar.OP
