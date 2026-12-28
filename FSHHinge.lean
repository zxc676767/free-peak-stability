import FSHExact
import FSGSharp

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FSH
open BP Ref ND Dimension
variable {s l a b t x y : ℝ}

theorem hinge (hs : 0 < 1+s) (hl : 0 ≤ l) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*|min (Ref.T s y) (Ref.T s l) -
      (base s l + slope s l*Ref.T s y)|)/2 ≤ Real.exp (-((1+s)*l))*l^2/2 :=
  hinge_of_log hs hl (FSG.sharp hs hl)

theorem hinge_lt (hs : 0 < 1+s) (hl : 0 < l) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*|min (Ref.T s y) (Ref.T s l) -
      (base s l + slope s l*Ref.T s y)|)/2 < Real.exp (-((1+s)*l))*l^2/2 :=
  hinge_lt_of_log hs hl (FSG.sharp_lt hs hl)

theorem hinge_eq_iff (hs : 0 < 1+s) (hl : 0 ≤ l) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*|min (Ref.T s y) (Ref.T s l) -
      (base s l + slope s l*Ref.T s y)|)/2 = Real.exp (-((1+s)*l))*l^2/2 ↔ l = 0 := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt (fun h' => (hinge_lt hs h').ne h)) hl
  intro h
  refine le_antisymm (hinge hs hl) ?_
  subst l
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_div]
  exact div_nonneg (integral_nonneg (fun y => by positivity)) (by norm_num)

end Planar.FSH

