import LOEnvelope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
namespace Planar.LO
open Dimension
variable {n : ℕ} {A B : Set (Space n)} {f g : Space n → ℝ}
  {x y z p q : Space n} {a b t : ℝ}
variable {u v : Space n} {X Y : Space n → Space n}

open Asymptotics

def riesz (n : ℕ) : Space n →L[ℝ] (Space n →L[ℝ] ℝ) := innerSL ℝ

theorem Graph.deriv (h : Graph A f X Y) (p : Space n) :
    HasFDerivAt (envelope f X) (riesz n (X p)) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id (by decide : 1<2))
  refine isBigO_iff.mpr ⟨2,Eventually.of_forall fun u => ?_⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h.remainder p u

theorem Graph.symmetric (h : Graph A f X Y) (p : Space n)
    (hp : DifferentiableAt ℝ X p) (u v : Space n) :
    ⟪fderiv ℝ X p u,v⟫ = ⟪u,fderiv ℝ X p v⟫ := by
  rw [real_inner_comm (fderiv ℝ X p v) u]
  exact second_derivative_symmetric h.deriv
    ((riesz n).hasFDerivAt.comp p hp.hasFDerivAt) u v

end Planar.LO
