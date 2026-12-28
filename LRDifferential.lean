import LRJacobian
import LRDet

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical Pointwise InnerProductSpace
namespace Planar.LR
open Dimension
variable {n : ℕ} {C S : Set (Space n)} {X Y : Space n → Space n}

def gap (X : Space n → Space n) (x : Space n) :=
  ‖fderiv ℝ X x - ContinuousLinearMap.id ℝ (Space n)‖

theorem gap_int (hC : IsCompact C) (hx : LipschitzWith 2 X) :
    IntegrableOn (gap X) C := by
  have hm : Measurable (gap X) := ((measurable_fderiv ℝ X).sub measurable_const).norm
  have hc : IntegrableOn (fun _ : Space n => 2 + ‖ContinuousLinearMap.id ℝ (Space n)‖) C :=
    integrableOn_const.mpr (Or.inr hC.measure_lt_top)
  apply hc.integrable.mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [gap,norm_norm]
  exact (norm_sub_le _ _).trans (add_le_add
    (by simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) hx) le_rfl)

theorem derivative_sum {x : Space n}
    (hs : ∀ z, X z + Y z = 2 • z)
    (hx : DifferentiableAt ℝ X x) (hy : DifferentiableAt ℝ Y x) (u : Space n) :
    fderiv ℝ X x u + fderiv ℝ Y x u = (2:ℝ) • u := by
  have h := hx.hasFDerivAt.add hy.hasFDerivAt
  have e : (fun z => X z + Y z) = (fun z => (2:ℝ) • id z) := by
    funext z
    simp only [hs,two_smul,id_eq]
  rw [e] at h
  rw [← ContinuousLinearMap.add_apply,h.unique ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul (2:ℝ))]
  rfl

theorem ae_estimate (hx : LipschitzWith 2 X) (hy : LipschitzWith 2 Y)
    (hs : ∀ x, X x + Y x = 2 • x)
    (hSym : ∀ x, DifferentiableAt ℝ X x →
      ∀ u v, ⟪fderiv ℝ X x u, v⟫_ℝ = ⟪u, fderiv ℝ X x v⟫_ℝ) :
    ∀ᵐ x, min (jac X x) (jac Y x) + (gap X x)^2 / 2 ≤ 1 := by
  filter_upwards [hx.ae_differentiableAt (μ:=volume),
    hy.ae_differentiableAt (μ:=volume)] with x h k
  have hx' : ‖fderiv ℝ X x‖ ≤ 2 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) hx
  have hy' : ‖fderiv ℝ Y x‖ ≤ 2 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) hy
  exact det_bound hx' hy' (derivative_sum hs h k) (hSym x h)

end Planar.LR
