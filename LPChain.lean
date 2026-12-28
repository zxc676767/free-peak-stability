import LPTag
import LPPrimitive

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Curve
variable (P : KL.Face A Y) {x y : ℝ}

theorem moment_eq (i : Fin 4) :
    (fun ω : Index => τ P ω.2 * tag i (unit P.l P.r) ω) =
      tag i ((Ioo P.l P.r).indicator (τ P)) := by
  funext ω
  simp only [tag,unit,indicator]
  split <;> ring

def graph (i : Fin 4) : Chain base where
  τ := fun ω => τ P ω.2
  m := tag i (unit P.l P.r)
  c := P.F P.l
  meas := (meas P).comp measurable_snd
  nn := Eventually.of_forall (fun _ => mul_nonneg (bit_nn _ _) (unit_nn _ _ _))
  mass := tag_int i (unit_int _ _)
  moment := by
    rw [moment_eq]
    apply tag_int
    rw [integrable_indicator_iff measurableSet_Ioo,← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact int P

theorem width (i : Fin 4) : (graph P i).width = P.r-P.l := by
  change (∫ ω, tag i (unit P.l P.r) ω ∂base) = _
  rw [tag_eval,unit_eval P.lr]

theorem tip (i : Fin 4) : (graph P i).tip = P.F P.r := by
  change P.F P.l + (∫ ω, τ P ω.2 * tag i (unit P.l P.r) ω ∂base) = _
  rw [moment_eq,tag_eval,integral_indicator measurableSet_Ioo,
    primitive P (right_mem_Icc.mpr P.lr)]
  ring

theorem threshold (h : First A Y X) (p : ℝ) (g : ℝ → ℝ) :
    (∫ z : ℝ, if p<τ P z then (Ioo P.l P.r).indicator g z else 0) =
    ∫ z in Ioo P.l (X p).1, g z := by
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  have hn : ∀ᵐ z : ℝ, z ≠ (X p).1 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with z hz
  by_cases ha : z ∈ Ioo P.l P.r
  · rw [indicator_of_mem ha]
    rcases lt_or_gt_of_ne hz with hk|hk
    · rw [if_pos (before P h p ha hk),indicator_of_mem (show z ∈ Ioo P.l (X p).1 from ⟨ha.1,hk⟩)]
    rw [if_neg (not_lt.mpr (after P h p ha hk)),indicator_of_not_mem
      (show z ∉ Ioo P.l (X p).1 from fun h => (not_lt.mpr hk.le) h.2)]
  have hu : z ∉ Ioo P.l (X p).1 := fun hw =>
    ha ⟨hw.1,hw.2.trans_le (P.support _ (h.1 p).1).2⟩
  simp only [indicator_of_not_mem ha,indicator_of_not_mem hu,ite_self]
end Curve

end Planar.LP
