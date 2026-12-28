import LeastDimension
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical Pointwise InnerProductSpace
namespace Planar.LR
open Dimension
variable {n : ℕ} {C S : Set (Space n)} {X Y : Space n → Space n}

abbrev Op (n : ℕ) := Space n →L[ℝ] Space n

theorem det_diag {L : Op n} {e : OrthonormalBasis (Fin n) ℝ (Space n)}
    {r : Fin n → ℝ} (ht : ∀ i, L (e i) = r i • e i) :
    L.det = ∏ i, r i := by
  have he : LinearMap.toMatrix e.toBasis e.toBasis L.toLinearMap = Matrix.diagonal r := by
    ext i j
    rw [LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
    have h : L (e.toBasis j) = r j • e.toBasis j := by
      rw [e.coe_toBasis,ht]
    rw [h,map_smul,Basis.repr_self,Matrix.diagonal_apply]
    by_cases he : i=j
    · subst i; simp
    simp [Finsupp.single_apply,he,Ne.symm he]
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix e.toBasis,he,Matrix.det_diagonal]

theorem norm_diag {L : Op n} {e : OrthonormalBasis (Fin n) ℝ (Space n)}
    {r : Fin n → ℝ} (ht : ∀ i, L (e i) = r i • e i)
    (hs : ∀ u v, ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ i, (r i - 1)^2 ≤ a) :
    ‖L - ContinuousLinearMap.id ℝ (Space n)‖^2 ≤ a := by
  rw [← Real.le_sqrt (norm_nonneg _) ha]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt ha,
    ← e.sum_sq_norm_inner,← e.sum_sq_norm_inner x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,inner_sub_right,
    ← hs,ht,real_inner_smul_left,← sub_one_mul, norm_mul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)

end Planar.LR
