import FSRef

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

theorem tail (s : ℝ) (hl : 0 ≤ l) (g : ℝ → ℝ) :
    (∫ y, (T s y - min (T s y) (T s l))*g y ∂noise) =
      Real.exp (-((1+s)*l)) * ∫ y, T s y * g (l+y) ∂noise := by
  rw [noise_int,noise_int,integral_Ici_eq_integral_Ioi,integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ioi,← integral_add_left_eq_self _ l,
    ← integral_indicator measurableSet_Ioi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : 0 < y
  · have hh : 0 < l+y := by linarith
    rw [indicator_of_mem (mem_Ioi.mpr hh),indicator_of_mem (mem_Ioi.mpr hy),
      min_eq_right ((T_strict s) (show l < l+y by linarith)).le,T_add,add_sub_cancel_left,
      neg_add,Real.exp_add,show -((1+s)*l) = -l+ -s*l by ring,Real.exp_add]
    ring
  rw [indicator_of_not_mem (show y ∉ Ioi (0:ℝ) from hy),mul_zero]
  by_cases hy' : l+y ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hy',show min (T s (l+y)) (T s l) = T s (l+y) from
    min_eq_left ((T_strict s).monotone (by linarith))]
    simp
  rw [indicator_of_not_mem hy']

theorem min_mean (hs : 0 < 1+s) (hl : 0 ≤ l) :
    (∫ y, min (T s y) (T s l) ∂noise) = (1-Real.exp (-((1+s)*l)))/(1+s) := by
  have h := tail s hl (fun _ => 1)
  simp only [mul_one] at h
  rw [integral_sub (lin_int hs) (min_int hs l),lin_mean hs] at h
  rw [← mul_div_assoc,mul_one] at h
  rw [sub_div]
  linarith only [h]

end Planar.FS
