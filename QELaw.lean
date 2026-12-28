import QENormal
import QECond

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


def sum (u v : ℝ) (ω : ℝ × ℝ) := v*(QL.latent ω.1 + 1/3) + u*ω.2

theorem sum_meas (u v : ℝ) : Measurable (sum u v) := by
  unfold sum QL.latent
  fun_prop

def limitLaw (u v : ℝ) : Measure ℝ := (CX.noise.prod normal).map (sum u v)

instance limit_prob (u v : ℝ) : IsProbabilityMeasure (limitLaw u v) :=
  isProbabilityMeasure_map (sum_meas u v).aemeasurable

theorem limit_cdf (hu : 0 < u) (v t : ℝ) :
    (limitLaw u v).real (Iic t) = limit u v t := by
  let F := fun y => QC.Phi ((t-v*(QL.latent y+1/3))/u)
  have hf : Integrable F CX.noise := by
    have hm : Continuous F := QS.Phi_cont.comp
      (show Continuous (fun y => (t-v*(QL.latent y+1/3))/u) by unfold QL.latent; fun_prop)
    exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => norm_Phi _)
  rw [limitLaw,Measure.real,Measure.map_apply (sum_meas u v) measurableSet_Iic]
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have h := conditional_error (ν:=normal) (sum_meas u v (measurableSet_Iic (a:=t))) hf
    (integrable_const (0:ℝ))
  rw [integral_zero] at h
  apply h
  intro y
  have he : Prod.mk y ⁻¹' (sum u v ⁻¹' Iic t) = Iic ((t-v*(QL.latent y+1/3))/u) := by
    ext x
    simp only [preimage,mem_setOf_eq,mem_Iic,sum,le_div_iff₀ hu]
    constructor <;> intro h' <;> linarith
  rw [he,normal_cdf]
  simp [F]

end Planar.QE
