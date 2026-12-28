import CenterOrder
import CenterModelTail
import CenterModel

/-! Remark 8.3, second assertion. The input from Section 3 is the
centered convex order. The unknown exponential moment need not
be assumed finite. -/
noncomputable section
open MeasureTheory
namespace Planar.Center

theorem centered_bound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Y : Ω → ℝ} {s α : ℝ} {n : ℕ}
    (hi : Integrable Y ν) (hs : 0 < s) (ha : α < 1+s)
    (ho : ConvexOrder ν (fun y => Y y - ∫ x, Y x ∂ν)
      (cube n) (fun x => W n s x - mu n s)) :
    Integrable (fun y => Real.exp (α * (Y y - ∫ x, Y x ∂ν))) ν ∧
    (∫ y, Real.exp (α * (Y y - ∫ x, Y x ∂ν)) ∂ν) ≤
      Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) := by
  rw [← centered_moment n hs ha]
  exact exp_of_convex_order (hi.sub (integrable_const _))
    ((W_integrable n hs).sub (integrable_const _)) ho (centered_integrable n hs ha)

end Planar.Center
