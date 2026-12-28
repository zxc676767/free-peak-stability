import HGProjection
import HGHom

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

/-- A shift and dilation can simultaneously match two coordinate lengths only if
the offset c vanishes. The estimate is uniform over all contraction factors. -/
theorem box_gap (hc : 0≤c) (ht : 0≤t) (hu : 0≤u) (hd : 0<d) (hd' : d≤1)
    (ha : t+c ≤ a) (ha' : u+c ≤ a) (z : Space (m+2)) :
    let P := box (m+1) c t
    let Q := shell (box (m+1) c u) z d
    volume.real P * (u-t) * c ≤ delta P Q*(2*a^2) := by
  intro P Q
  have h₁ := (box_slab hc ht hu hd hd' ha ha' 0 z).1
  have h₂ := (box_slab hc ht hu hd hd' ha ha' (Fin.succ 0) z).2
  simp only [side,if_true,Fin.succ_ne_zero,if_false] at h₁ h₂
  have h₃ := mul_nonneg (delta_nn P Q) ((add_nonneg hu hc).trans ha')
  change volume.real P * (t+c) ≤ volume.real P*(d*(u+c)) + delta P Q*a at h₁
  change volume.real P * (d*u) ≤ volume.real P*t + delta P Q*a at h₂
  linarith only [mul_le_mul_of_nonneg_right h₁ hu,mul_le_mul_of_nonneg_right h₂ (add_nonneg hu hc),
    mul_le_mul_of_nonneg_left ha' h₃,mul_nonneg h₃ hc]

theorem num_bound (m : ℕ) (hc : 0≤c) (hy : y ∈ Ioo (1:ℝ) 2) (hy' : y' ∈ Ioo (3:ℝ) 4) :
    ((T s 1)^(m+2)*(T s 3-T s 2))*c ≤
    volume.real (box (m+1) c (T s y))*(T s y'-T s y)*c := by
  have hp := T_pos s (zero_lt_one.trans hy.1)
  have hh := T_pos s one_pos
  have hv : (T s 1)^(m+2) ≤ volume.real (box (m+1) c (T s y)) := by
    rw [box_vol _ hc hp.le,pow_succ',mul_comm (T s y+c),mul_comm (T s 1)]
    apply mul_le_mul (pow_le_pow_left₀ hh.le (T_strict s hy.1).le _)
      ((T_strict s hy.1).le.trans (le_add_of_nonneg_right hc)) hh.le (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hv (sub_le_sub (T_strict s hy'.1).le (T_strict s hy.2).le)
      (sub_nonneg.mpr (T_strict s (by norm_num : (2:ℝ)<3)).le) measureReal_nonneg) hc

theorem box_contracted (hc : 0≤c) (hc' : c≤1) (hy : y ∈ Ioo (1:ℝ) 2) (hy' : y' ∈ Ioo (3:ℝ) 4)
    (hd : 0<d) (hd' : d≤1) (z : Space (m+2)) :
    coeff m s*c ≤ delta (box (m+1) c (T s y)) (shell (box (m+1) c (T s y')) z d) := by
  have h₀ := T_pos s (by norm_num : (0:ℝ)<4)
  have hp := T_pos s (zero_lt_one.trans hy.1)
  have hp' := T_pos s ((by norm_num : (0:ℝ)<3).trans hy'.1)
  rw [coeff,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (num_bound m hc hy hy').trans (box_gap hc hp.le hp'.le hd hd'
    (add_le_add (T_strict s (hy.2.trans (by norm_num : (2:ℝ)<4))).le hc')
    (add_le_add (T_strict s hy'.2).le hc') z)

theorem empty_bound (hc : 0≤c) (hc' : c≤1) (hy : y ∈ Ioo (1:ℝ) 2) (hy' : y' ∈ Ioo (3:ℝ) 4) :
    coeff m s*c ≤ volume.real (box (m+1) c (T s y)) := by
  have h₀ := T_pos s (by norm_num : (0:ℝ)<4)
  have hp := T_pos s (zero_lt_one.trans hy.1)
  rw [coeff,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply (num_bound m hc hy hy').trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have h₁ := T_strict s hy'.2
  have h₂ : T s y < T s y' := T_strict s (hy.2.trans ((by norm_num : (2:ℝ)<3).trans hy'.1))
  apply (mul_le_of_le_one_right (sub_nonneg.mpr h₂.le) hc').trans
  nlinarith only [h₀,h₁,hp,sq_nonneg (T s 4)]

end Planar.HG
