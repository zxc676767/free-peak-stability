import LPWeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Data
variable (M : Data μ) {w : Ω → ℝ} {R : ℝ}

def balanced (w : Ω → ℝ) : Prop :=
  ((∫ ω, w ω * M.U.m ω ∂μ) = ∫ ω, w ω * M.D.m ω ∂μ) ∧
  ((∫ ω, w ω * M.l ω ∂μ) + (∫ ω, w ω * (M.U.τ ω * M.U.m ω) ∂μ) +
    (∫ ω, w ω * (M.D.τ ω * M.D.m ω) ∂μ) = ∫ ω, w ω * M.r ω ∂μ)

theorem rest (h : Weight μ w R) (hb : M.balanced w) (h₀ : M.balanced (fun _ => 1)) :
    M.balanced (fun ω => R-w ω) := by
  simp only [balanced,one_mul] at h₀
  rw [balanced,h.split M.U.mass,h.split M.D.mass,h.split M.il,h.split M.ir,
    h.split M.U.moment,h.split M.D.moment]
  constructor
  · rw [hb.1,h₀.1]
  linarith only [hb.2,congrArg (fun a => R*a) h₀.2]

def build (h : Weight μ w R) (hb : M.balanced w) : Fan μ where
  U := M.U.change h 0
  D := M.D.change h (∫ ω, w ω*M.l ω ∂μ)
  balance := hb.1
  left := by
    change 0 ≤ 0 + ∫ ω, w ω*M.l ω ∂μ
    rw [zero_add]
    apply integral_nonneg_of_ae
    filter_upwards [h.bounds,M.nl] with ω hw hl
    exact mul_nonneg hw.1 hl
  right := by
    rw [Chain.tip_change,Chain.tip_change,zero_add,add_left_comm,← add_assoc,hb.2]
    apply integral_nonneg_of_ae
    filter_upwards [h.bounds,M.nr] with ω hw hr
    exact mul_nonneg hw.1 hr
end Data

end Planar.LP
