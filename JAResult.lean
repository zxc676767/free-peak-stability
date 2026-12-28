import JAMoment
import JAAux
import QEPush

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


theorem center_moments (hb : 0 ≤ b) : QP.Moments (center b) (fun x => x) b (2*b) := by
  rcases hb.eq_or_lt with rfl|h
  · rw [center_zero]
    exact ⟨measurable_id,integrable_dirac,integrable_dirac,integrable_dirac,by simp,by simp,by simp⟩
  exact QE.push_moments (moments h)

theorem spec (hb : 0 < b) (hb' : b ≤ 1) :
    QP.Spec CX.noise (out b) (score b) b (2*b) := by
  have hm := take_mp hb
  refine ⟨hm.measurable.pow_const b,(moments hb).pull hm,aux b,b+Real.log (Real.Gamma (b+1)),
    aux_meas _,aux_nn hb,aux_concave hb hb',?_,?_⟩
  · change CX.noise.map ((fun x : ℝ => x^b) ∘ take b) = _
    rw [←Measure.map_map (by fun_prop) hm.measurable,hm.map_eq,map_power hb]
  filter_upwards [hm.quasiMeasurePreserving.ae (law_positive hb)] with e he
  have ho : 0 ≤ out b e := Real.rpow_nonneg he.le _
  refine ⟨(aux_pos hb).mpr ho,?_⟩
  rw [aux_log hb ho,out,Real.rpow_rpow_inv he.le hb.ne',score]
  ring

end Planar.JA
