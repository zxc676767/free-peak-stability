import LPContact
import Mathlib.Analysis.Convex.Deriv

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Curve
variable (P : KL.Face A Y) {x y : ℝ}

def τ (x : ℝ) := -derivWithin (-P.F) (Ioi x) x

theorem meas : Measurable (τ P) := (measurable_derivWithin_Ioi (-P.F)).neg

theorem deriv (hx : x∈Ioo P.l P.r) : HasDerivWithinAt P.F (τ P x) (Ioi x) x := by
  rw [← interior_Icc] at hx
  simpa only [Pi.neg_apply,neg_neg,τ] using
    (P.concave.neg.hasDerivWithinAt_rightDeriv_of_mem_interior hx).neg

theorem left_slope (hx : x ∈ Ioo P.l P.r) (hy : y ∈ Icc P.l P.r) (he : x<y) :
    P.F y - P.F x ≤ τ P x * (y-x) := by
  have h := P.concave.slope_le_of_hasDerivWithinAt_Ioi (Ioo_subset_Icc_self hx) hy he (deriv P hx)
  rwa [slope_def_field,div_le_iff₀ (sub_pos.mpr he)] at h

theorem right_slope (hx : x ∈ Icc P.l P.r) (hy : y ∈ Ioo P.l P.r) (he : x<y) :
    τ P y * (y-x) ≤ P.F y - P.F x := by
  rw [← interior_Icc] at hy
  have h := (P.concave.neg.slope_le_leftDeriv_of_mem_interior hx hy he).trans
    (P.concave.neg.leftDeriv_le_rightDeriv_of_mem_interior hy)
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr he),Pi.neg_apply,Pi.neg_apply] at h
  rw [τ,neg_mul]
  linarith only [h]

/-- First (leftmost) contact with a given support line. -/
def First (A : Set E) (Y : E →ₗ[ℝ] ℝ) (X : ℝ → E) :=
  Exposed A Y X ∧ ∀ p, ∀ w∈A, w.1 < (X p).1 → Y w - p*w.1 < Y (X p) - p*(X p).1

theorem first (hA : KL.Body A) (Y : E →ₗ[ℝ] ℝ) : ∃ X, First A Y X := by
  obtain ⟨Z,hZ⟩ := exposed_exists hA.compact hA.nonempty Y
  let S := fun p => A ∩ {w | Y w - p*w.1 = Y (Z p) - p*(Z p).1}
  have hk (p) : IsCompact (S p) := hA.compact.inter_right
    (isClosed_eq (Y.continuous_of_finiteDimensional.sub
      (continuous_const.mul continuous_fst)) continuous_const)
  have ht (p) := (hk p).exists_isMinOn (show (S p).Nonempty from ⟨Z p,(hZ p).1,rfl⟩)
    continuous_fst.continuousOn
  choose X hX using ht
  refine ⟨X,fun p => ⟨(hX p).1.1,fun w hw =>
    ((hZ p).2 _ hw).trans_eq (hX p).1.2.symm⟩,?_⟩
  intro p w hw he
  apply lt_of_le_of_ne (((hZ p).2 _ hw).trans_eq (hX p).1.2.symm)
  intro hf
  exact (not_le.mpr he) ((hX p).2 (show w ∈ S p from ⟨hw,hf.trans (hX p).1.2⟩))
end Curve

end Planar.LP
