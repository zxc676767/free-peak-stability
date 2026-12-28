import KMGlobal

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

def testValue := numerator / Real.sqrt energy

theorem test_sq :
    testValue^2 = 35475184039905938677561 / 519347991984961600000000 := by
  rw [testValue,div_pow,Real.sq_sqrt strict_gain.1.le]
  norm_num [numerator,energy,speed,Warp.V,Warp.Q,Warp.P,Warp.L,a,b,k,X,Y]

/-- An enclosure of the tested expression. The upper endpoint does not
assert an upper bound for the optimum over densities. -/
theorem test_interval :
    261356376402204977 / 10^18 < testValue ∧
      testValue < 261356376402204978 / 10^18 := by
  have h₀ : 0 < testValue := lt_trans (by norm_num) strict_gain.2
  have h₁ : (261356376402204977 / 10^18 : ℝ)^2 < testValue^2 := by
    rw [test_sq]
    norm_num
  have h₂ : testValue^2 < (261356376402204978 / 10^18 : ℝ)^2 := by
    rw [test_sq]
    norm_num
  constructor
  · exact lt_of_not_ge fun h => not_le_of_gt h₁ (pow_le_pow_left₀ h₀.le h 2)
  exact lt_of_not_ge fun h => not_le_of_gt h₂ (pow_le_pow_left₀ (by norm_num) h 2)

theorem certified_liminf :
    ((261356376402204977 / 10^18 : ℝ) : EReal) <
      liminf (fun ε => ((FP.modulus 3 0 ε/Real.sqrt ε : ℝ) : EReal)) (𝓝[>] (0:ℝ)) :=
  (EReal.coe_lt_coe_iff.mpr test_interval.1).trans_le three_exact_lower

/-- Uniform strict improvement over the relaxed scalar product test,
simultaneously at every threshold. -/
theorem beats_products :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x : ℝ, 0 ≤ x →
      Real.sqrt 12 * mass3 x / 6 + 2356376402204977 / 10^18 <
        FP.modulus 3 0 ε / Real.sqrt ε := by
  filter_upwards [global_bound.for_all_small test_interval.1] with ε he
  intro x hx
  exact lt_trans (by linarith only [product_ceiling hx]) he
end Planar.JW.Patch
