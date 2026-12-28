import ZUBase

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u d₀ y z : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {f : Space (m+2) → ℝ}
  {d l a b : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

theorem rad_limit (s y : ℝ) (hl : Tendsto l atTop (𝓝 0)) :
    Tendsto (fun j => rad s (l j) y) atTop (𝓝 (T s y)) := by
  simpa only [mul_zero,add_zero] using (hl.const_mul 2).const_add (T s y)

theorem prefactor {n : ℕ} (hn : 0<n) (s : ℝ) (hu : 0<u) (hu' : u≤1)
    (hy : 0<y) (hz : 0<z) :
    rad s u y^n*|shift s u y z| ≤
      3^n*(1+(T s z)⁻¹)*(1+T s y^n) := by
  have h := rad_pos s hu hy
  have k := rad_pos s hu hz
  have ht := T_pos s hy
  have ht' := T_pos s hz
  have ha : rad s u y≤3*max 1 (T s y) := by
    unfold rad
    linarith only [hu',le_max_left (1:ℝ) (T s y),le_max_right (1:ℝ) (T s y)]
  have hb : 1≤3*max 1 (T s y) := by linarith only [le_max_left (1:ℝ) (T s y)]
  have hc : |shift s u y z| ≤ (rad s u y)⁻¹ + (T s z)⁻¹ := by
    refine (abs_sub ..).trans ?_
    rw [abs_of_pos (inv_pos.mpr h),abs_of_pos (inv_pos.mpr k)]
    exact add_le_add le_rfl ((inv_le_inv₀ k ht').mpr (le_add_of_nonneg_right (by positivity)))
  have hd : (max 1 (T s y))^n ≤ 1+T s y^n := by
    rcases le_total (T s y) 1 with h'|h'
    · rw [max_eq_left h',one_pow]
      exact le_add_of_nonneg_right (pow_nonneg ht.le _)
    rw [max_eq_right h']
    exact le_add_of_nonneg_left zero_le_one
  have hp := pow_le_pow_left₀ h.le ha n
  have hq : rad s u y^n*(rad s u y)⁻¹ ≤ (3*max 1 (T s y))^n := by
    have h₀ : rad s u y^n*(rad s u y)⁻¹ = rad s u y^(n-1) := by
      rw [←div_eq_mul_inv,div_eq_iff h.ne',←pow_succ,Nat.sub_add_cancel hn]
    rw [h₀]
    exact (pow_le_pow_left₀ h.le ha _).trans (pow_le_pow_right₀ hb (Nat.sub_le n 1))
  refine (mul_le_mul_of_nonneg_left hc (pow_nonneg h.le n)).trans ?_
  rw [mul_add]
  refine (add_le_add hq (mul_le_mul_of_nonneg_right hp (inv_pos.mpr ht').le)).trans ?_
  rw [←mul_one_add,mul_pow,mul_right_comm (3^n) _ (1+T s y^n)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)

end Planar.ZU
