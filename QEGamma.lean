import QEBase
import QGGamma

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


open QC

def smooth (n : ℕ) (c L t y : ℝ) := Phi ((t*L-QL.A c y)/Real.sqrt (n:ℝ))

theorem smooth_int (n : ℕ) (c L t : ℝ) : Integrable (smooth n c L t) CX.noise := by
  have hm : Continuous (smooth n c L t) :=
    QS.Phi_cont.comp ((continuous_const.sub (A_cont c)).div_const _)
  exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_Phi _)

theorem phi_abs (a b : ℝ) : |Phi a - Phi b| ≤ |a-b|/TG.K := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (QS.Phi_inc.monotone h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact QS.Phi_lip h
  rw [abs_sub_comm,abs_sub_comm a,abs_of_nonneg (sub_nonneg.mpr (QS.Phi_inc.monotone h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact QS.Phi_lip h

theorem conditional_gamma (hn : 0 < n) (hL : 0 < L) (t c x y : ℝ) :
    |(gamma n).real {z | obs c L (x,y,z) ≤ t} - smooth n c L t y| ≤
      QG.constant / Real.sqrt (n:ℝ) + |x| / Real.sqrt (n:ℝ) / TG.K := by
  let a := (t*L-QL.A c y-x)/Real.sqrt (n:ℝ)
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  have he : (gamma n).real {z | obs c L (x,y,z) ≤ t} =
      (Center.cube n).real {w | Center.W n 0 w-(n:ℝ) ≤ Real.sqrt (n:ℝ)*a} := by
    have hm : Measurable (fun z : ℝ => obs c L (x,y,z)) :=
      (obs_cont c L).measurable.comp (measurable_const.prodMk (measurable_const.prodMk
        measurable_id))
    rw [gamma,Measure.real,Measure.map_apply ((Center.W_measurable n 0).sub measurable_const)
      (measurableSet_le hm measurable_const),Measure.real]
    congr 2
    ext w
    simp only [preimage,mem_setOf_eq,obs,div_le_iff₀ hL,a,mul_div_cancel₀ _ hp.ne']
    constructor <;> intro h <;> linarith
  rw [he]
  apply (abs_sub_le _ (Phi a) _).trans
  apply add_le_add (QG.gamma_error hn a)
  unfold smooth
  apply (phi_abs _ _).trans_eq
  unfold a
  rw [← sub_div,show t*L-QL.A c y-x-(t*L-QL.A c y) = -x by ring,
    abs_div,abs_neg,abs_of_pos hp]

end Planar.QE
