import FLGauge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

def factor (n : ℕ) (s : ℝ) := 1+2/ref n s 1

theorem ref_pos (hs : 0 < 1+(n:ℝ)*s) (hd : 0 < d) : 0 < ref n s d := by
  rw [Flat.p_formula]
  exact div_pos (mul_pos (Real.exp_pos _) (pow_pos (T_pos _ hd) _)) (mass_pos (T_arc s) hs)

theorem factor_pos (hs : 0 < 1+(n:ℝ)*s) : 0 < factor n s :=
  add_pos one_pos (div_pos (by norm_num) (ref_pos hs one_pos))

theorem scale_lower {m m' l : ℝ}
    (hl : 0 ≤ l) (hs : 0 < 1+(n:ℝ)*s)
    (he : (1-m'/m) * ref n s 1 ≤ 2*l) (hc : factor n s*l ≤ 1/2) :
    -(2*factor n s*l) ≤ 1 - ((1-l)*(m'/m))⁻¹ := by
  have hp := ref_pos hs one_pos
  have h₁ : 1-factor n s*l ≤ (1-l)*(m'/m) := by
    have h₂ := (le_div_iff₀ hp).mpr he
    have h₃ : 0 ≤ 2*l/ref n s 1 := by positivity
    have h₄ : 0 ≤ 1-l := by
      unfold factor at hc
      rw [add_mul,one_mul,div_mul_eq_mul_div] at hc
      linarith only [hc,h₃]
    rw [factor,add_mul,one_mul,div_mul_eq_mul_div]
    linarith only [mul_le_mul_of_nonneg_left h₂ h₄,mul_nonneg hl h₃]
  have h₂ : 1/2 ≤ (1-l)*(m'/m) := by linarith only [hc,h₁]
  have hu : 0 < (1-l)*(m'/m) := lt_of_lt_of_le (by norm_num) h₂
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ hu]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg (factor_pos hs).le hl)]

theorem peak_lower (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hc : c ∈ BP.interval (-s)) (ha : Approx s c f g)
    (hh : Law s h) (he : BL.mean h = Center.mu n s)
    (hl : BL.tv f h ≤ lost n s c) (hsmall : factor n s * lost n s c ≤ 1/2) :
    -(2 * factor n s * lost n s c) ≤
      1-M f/(M h * Real.exp (-BP.time (-s) c)) := by
  have hu : (1-M h/M g) * ref n s 1 ≤ 2*lost n s c := by
    apply (gauge_tv ha.law hh hn hs ha.mean he one_pos).trans
    apply (triangle ha.law ha.src hh).trans
    rw [tv_symm g f]
    linarith only [(ha.bounds hn hs hc).2,hl]
  have heq : M f/(M h * Real.exp (-BP.time (-s) c)) =
      ((1-lost n s c)*(M h/M g))⁻¹ := by
    have hr : 0 < 1-lost n s c := (Flat.ratio_density hs (MT.time_pos hc)).1
    have h₀ := ha.src.M_eq.1
    have h₁ := hh.M_eq.1
    rw [Real.exp_neg,ha.peak]
    field_simp
    ring
  rw [heq]
  exact scale_lower (Flat.small_nonneg hs _) hs hu hsmall

end Planar.FL

