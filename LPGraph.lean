import LPChain

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Curve
variable (P : KL.Face A Y) {x y : ℝ}

theorem tail (h : First A Y X) (p : ℝ) (g : ℝ → ℝ) (i : Fin 4) :
    (graph P i).tail (tag i ((Ioo P.l P.r).indicator g)) p =
      ∫ z in Ioo P.l (X p).1, g z := by
  rw [← threshold P h,← tag_eval i,Chain.tail]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  rw [Chain.cut_eval]
  simp only [tag,graph]
  split <;> simp

theorem graph_x (h : First A Y X) (i : Fin 4) (p : ℝ) :
    (graph P i).x p = (X p).1 - P.l := by
  change (graph P i).tail (tag i (unit P.l P.r)) p = _
  rw [unit,tail P h,setIntegral_const,Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr (P.support _ (h.1 p).1).1),smul_eq_mul,mul_one]

theorem graph_y (h : First A Y X) (i : Fin 4) (p : ℝ) :
    (graph P i).y p = Y (X p) := by
  change P.F P.l + (graph P i).tail
    (fun ω => τ P ω.2 * tag i (unit P.l P.r) ω) p = _
  rw [moment_eq,tail P h,primitive P (P.support _ (h.1 p).1),(P.peak h.1 p).2.1]
  ring
end Curve

end Planar.LP
