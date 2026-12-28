import MEBlock
import MTSystem

/-! A complete test system for the simultaneous constraints.
The exponential integrability margin covers every polynomial degree. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}

open BP Ref
variable {r i : ℕ}

theorem order_margin (hs : 0 < 1+(n:ℝ)*s) :
    ∃ v : ℝ, max 0 (-(n:ℝ)*s) < v ∧ v < 1 := by
  have hh : max 0 (-(n:ℝ)*s) < 1 := max_lt zero_lt_one (by linarith)
  exact exists_between hh

theorem exp_control (i : ℕ) (ha : 0 < x) (hy : 0 ≤ y) :
    y^i ≤ ((i.factorial:ℝ)/x^i)*Real.exp (x*y) := by
  have hp := (div_le_iff₀ (by positivity : 0 < (i.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp _ (mul_nonneg ha.le hy) i)
  rw [mul_pow] at hp
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity),mul_comm (i.factorial:ℝ)]
  exact hp

theorem time_power_int (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (i : ℕ) :
    IntegrableOn (fun t => (1+t)^n * |time s t ^ i| * weight s t) (interval s) := by
  obtain ⟨v,hv,hv'⟩ := order_margin hs
  rw [weighted_int (fun t => (1+t)^n * |time s t ^ i|)]
  simp_rw [time_T]
  have hm : Continuous (fun y => (1+T s y)^n * |y^i| * Real.exp (-y)) :=
    ((continuous_const.add (T_continuous s)).pow n |>.mul (continuous_id.pow i).abs).mul
      (Real.continuous_exp.comp continuous_id.neg)
  refine ((HR.envelope_int hn hs hv).const_mul ((i.factorial:ℝ)/(1-v)^i)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  have hp := T_pos s hy'
  rw [Real.norm_of_nonneg (by positivity),abs_of_nonneg (pow_nonneg hy'.le _)]
  calc
    _ ≤ (1+T s y)^n * (((i.factorial:ℝ)/(1-v)^i)*Real.exp ((1-v)*y)) * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_control i (sub_pos.mpr hv') hy'.le) (by positivity)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, show (1-v)*y+ -y = -v*y by ring]
      ring

theorem mixed_system (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hq : Orders n s q k)
    (h₁ : ∀ i < k, q i ≠ 1) (r : ℕ) :
    System (interval s) n (weight s) (mixedTest s r q) (r+k) := by
  have h := system hn hs hq
  refine ⟨h.dom,hn,h.wc,h.wp,fun _ _ => by simp [mixedTest,block],?_,?_,
    mixed_cheb s r hq.distinct h₁⟩
  · intro i hi
    by_cases he : i ≤ r
    · unfold mixedTest block
      simp only [if_pos he]
      exact (time_cont s).pow i
    have e : mixedTest s r q i = orderTest s q (i-r-1+1) := by
      ext t; simp [mixedTest,block,if_neg he,wave,orderTest]
    rw [e]
    exact h.cont _ (by omega)
  intro i hi
  by_cases he : i ≤ r
  · simpa only [mixedTest,block,if_pos he] using time_power_int hn hs i
  have e : mixedTest s r q i = orderTest s q (i-r-1+1) := by
    ext t; simp [mixedTest,block,if_neg he,wave,orderTest]
  rw [e]
  exact h.int _ (by omega)

end Planar.MT
