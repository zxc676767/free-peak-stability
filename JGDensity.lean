import JGRaw
import JGMarginal
import JHLaw

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

theorem law_prob (hn : 0 < n) (h : k ≤ n) : IsProbabilityMeasure (law h) := by
  letI := cond_prob hn
  exact isProbabilityMeasure_map (take_meas h).aemeasurable

theorem law_self (n : ℕ) : law (le_refl n) = JH.cond n := by
  rw [law,show take (le_refl n) = id from rfl,Measure.map_id]

theorem law_raw (hn : 0 < n) (h : k ≤ n) :
    law h = (raw k).withDensity (fun x => ENNReal.ofReal (tail n k x / JH.F n n)) := by
  erw [law,JH.cond,Measure.map_smul,prefix_raw,
    ← withDensity_smul _ (tail_meas n k).ennreal_ofReal]
  congr 1
  ext x
  rw [Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_div_of_pos (F_pos hn),div_eq_mul_inv,mul_comm]

theorem law_density (hn : 0 < n) (h : k ≤ n) :
    law h = volume.withDensity (fun x => ENNReal.ofReal (dens n k x)) := by
  rw [law_raw hn h,raw_density,← withDensity_mul _ (ex_meas k).ennreal_ofReal
    ((tail_meas n k).div_const _).ennreal_ofReal]
  congr 1
  ext x
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (ex_nn x)]
  by_cases hx : 0 ≤ x <;> simp [dens,ex,hx,mul_div_assoc]

theorem law_pos (hn : 0 < n) (h : k ≤ n) : ∀ᵐ x ∂law h, 0 < dens n k x := by
  rw [law_density hn h,ae_withDensity_iff (dens_meas _ _).ennreal_ofReal]
  exact Eventually.of_forall fun _ h => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)

theorem tail_pos (hn : 0 < n) (h : k ≤ n) : ∀ᵐ x ∂law h, 0 < tail n k x := by
  rw [law_raw hn h,ae_withDensity_iff ((tail_meas _ _).div_const _).ennreal_ofReal]
  filter_upwards with x hx
  have hpos := (lt_div_iff₀ (F_pos hn)).mp (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx))
  simpa using hpos

theorem law_nn (hn : 0 < n) (h : k ≤ n) : ∀ᵐ x ∂law h, 0 ≤ x := by
  rw [law_raw hn h]
  exact (raw_nn k).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))

theorem info_formula (hn : 0 < n) (h : k ≤ n) :
    ∀ᵐ x ∂law h, info (dens n k) x =
      S k x - Real.log (tail n k x) + Real.log (JH.F n n) := by
  filter_upwards [tail_pos hn h,law_nn hn h] with x hx hx'
  rw [info,dens,if_pos hx', Real.log_div (by positivity) (F_pos hn).ne',
    Real.log_mul (by positivity) hx.ne', Real.log_exp]
  ring

end Planar.JG
