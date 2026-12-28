import FSHNear

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FSH
open BP Ref ND Dimension
variable {s l a b t x y : ℝ}

theorem hinge_of_log (hs : 0 < 1+s) (hl : 0 ≤ l)
    (hg : (1+s)*l^2 ≤ 2 → Real.exp (FSG.G s l)-1 ≤ (1+s)*l^2/2) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*|min (Ref.T s y) (Ref.T s l) -
      (base s l + slope s l*Ref.T s y)|)/2 ≤ Real.exp (-((1+s)*l))*l^2/2 := by
  have he : error s l ≤ Real.exp (-((1+s)*l))*l^2/2 := by
    by_cases hc : (1+s)*l^2 ≤ 2
    · rw [near_eq hs hl hc]
      refine le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hg hc) (Real.exp_pos _).le) hs.le) ?_
      apply le_of_eq
      field_simp
      ring
    exact far hs hl hc
  rw [error,CX.noise_int,integral_Ici_eq_integral_Ioi] at he
  exact he


theorem hinge_lt_of_log (hs : 0 < 1+s) (hl : 0 < l)
    (hg : (1+s)*l^2 ≤ 2 → Real.exp (FSG.G s l)-1 < (1+s)*l^2/2) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*|min (Ref.T s y) (Ref.T s l) -
      (base s l + slope s l*Ref.T s y)|)/2 < Real.exp (-((1+s)*l))*l^2/2 := by
  have he : error s l < Real.exp (-((1+s)*l))*l^2/2 := by
    by_cases hc : (1+s)*l^2 ≤ 2
    · rw [near_eq hs hl.le hc]
      refine lt_of_lt_of_eq (div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (hg hc) (Real.exp_pos _)) hs) ?_
      field_simp
      ring
    exact far_lt hs hl.le hc
  rw [error,CX.noise_int,integral_Ici_eq_integral_Ioi] at he
  exact he

end Planar.FSH

