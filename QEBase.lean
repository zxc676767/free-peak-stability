import QLMixed
import QSPhi

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


def gamma (e : ℕ) := (Center.cube e).map (fun z => Center.W e 0 z - (e:ℝ))
def law (P : Measure ℝ) (e : ℕ) := P.prod (CX.noise.prod (gamma e))
def obs (c L : ℝ) (ω : ℝ × ℝ × ℝ) := (ω.1 + (QL.A c ω.2.1 + ω.2.2))/L
def limit (u v t : ℝ) := ∫ y, QC.Phi ((t-v*(QL.latent y+1/3))/u) ∂CX.noise

instance gamma_prob (e : ℕ) : IsProbabilityMeasure (gamma e) :=
  isProbabilityMeasure_map ((Center.W_measurable e 0).sub measurable_const).aemeasurable

instance law_prob (P : Measure ℝ) [IsProbabilityMeasure P] (e : ℕ) :
    IsProbabilityMeasure (law P e) := by unfold law; infer_instance

theorem A_cont (c : ℝ) : Continuous (QL.A c) := by unfold QL.A QL.latent; fun_prop

theorem obs_cont (c L : ℝ) : Continuous (obs c L) := by
  unfold obs QL.A QL.latent
  fun_prop

theorem norm_Phi (t : ℝ) : ‖QC.Phi t‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (QC.Phi_bounds t).1]
  exact (QC.Phi_bounds t).2

end Planar.QE
