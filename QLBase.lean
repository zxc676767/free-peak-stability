import CXNoise
import CenterModelLaw
import Mathlib.Analysis.Convex.Deriv

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

abbrev X (k : ℕ) := ℝ × (Fin k → ℝ)
def latent (e : ℝ) := Real.exp (-e/2)-1
def scale (D e : ℝ) := Real.exp (latent e / D)
def block (k : ℕ) (D : ℝ) (z : X k) : X k := (scale D z.1, scale D z.1 • z.2)
def weight (D x : ℝ) := 1+D*Real.log x
def body (k : ℕ) (D : ℝ) :=
  {x : X k | x.1 ∈ Ioc 0 1 ∧ 0 < weight D x.1 ∧ (∀ i, x.2 i ∈ Icc 0 x.1)}
def density (k : ℕ) (D : ℝ) (x : X k) :=
  if x ∈ body k D then 2*D*weight D x.1/x.1^(k+1) else 0

theorem scale_pos (D e : ℝ) : 0 < scale D e := Real.exp_pos _
theorem latent_cont : Continuous latent := by unfold latent;fun_prop
theorem scale_cont (D : ℝ) : Continuous (scale D) := by unfold scale latent;fun_prop
theorem block_cont (k : ℕ) (D : ℝ) : Continuous (block k D) :=
  ((scale_cont D).comp continuous_fst).prodMk (((scale_cont D).comp continuous_fst).smul continuous_snd)

theorem weight_scale (hD : 0 < D) (e : ℝ) :
    weight D (scale D e) = Real.exp (-e/2) := by
  rw [weight,scale,Real.log_exp,mul_div_cancel₀ _ hD.ne',latent]
  ring

theorem weight_meas (D : ℝ) : Measurable (weight D) := by unfold weight;fun_prop

theorem body_meas (k : ℕ) (D : ℝ) : MeasurableSet (body k D) := by
  have h : MeasurableSet {x : X k | ∀ i, x.2 i ∈ Icc 0 x.1} := by
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)).inter
      (measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_fst)
  exact (measurable_fst measurableSet_Ioc).inter
    ((((weight_meas D).comp measurable_fst) measurableSet_Ioi).inter h)

theorem density_meas (k : ℕ) (D : ℝ) : Measurable (density k D) :=
  Measurable.ite (body_meas k D)
    ((measurable_const.mul ((weight_meas D).comp measurable_fst)).div (measurable_fst.pow_const _))
    measurable_const

theorem density_pos (hD : 0 < D) {x : X k} : 0 < density k D x ↔ x ∈ body k D := by
  rw [density]
  split_ifs with hx
  · exact iff_of_true (div_pos (mul_pos (by positivity) hx.2.1) (pow_pos hx.1.1 _)) hx
  simp [hx]

theorem density_nn (k : ℕ) (hD : 0 < D) (x : X k) : 0 ≤ density k D x := by
  by_cases hx : x ∈ body k D
  · exact ((density_pos hD).mpr hx).le
  simp [density,hx]

end Planar.QL
