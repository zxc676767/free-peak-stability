import BBIDrift
import BBIGap
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBI
open BAV BBX YH ICZ
variable {ε η c d x y z : ℝ}

open Dimension
/-- For every fixed pair of cuts in the indicated range the boundary premium
coexists with an explicit positive shortfall from the full modulus. -/
theorem family (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (he : ε<η) :
    ∃ (f : ℝ → Space 3 → ℝ) (d : ℝ → ℝ),
      Realizes 0 (cut 3 ε) (cut 3 η) (mark 3 ε) f ∧
      Tendsto d (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto (fun b => FP.dist 0 (f (d b))/Real.sqrt b) (𝓝[>] 0)
        (𝓝 (boundaryCoeff 3 0 ε)) ∧
      (∀ᶠ b in 𝓝[>] 0, V.errorV 0 (f (d b))=b ∧
        interiorCoeff 3 0 ε*Real.sqrt b < FP.dist 0 (f (d b)) ∧
        FP.dist 0 (f (d b)) + 21/100*Real.sqrt b < FP.modulus 3 0 b) := by
  obtain ⟨f,d,hf,hd,hb,ht⟩ := recover hε hη he
  have h := (BBX.coeffs (m:=1) (s:=0) (by norm_num) hε he).2.2.2
  refine ⟨f,d,hf,hd,ht,?_⟩
  filter_upwards [hb,ht.eventually_const_lt h,uniform_gap hε (G:=fun b => f (d b)) ht,
    eventually_mem_nhdsWithin] with b h₁ h₂ h₃ h₄
  exact ⟨h₁,(lt_div_iff₀ (Real.sqrt_pos.mpr h₄)).mp h₂,h₃⟩

end Planar.BBI
