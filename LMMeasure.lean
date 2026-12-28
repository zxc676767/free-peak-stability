import LKResult
import LLBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LM
open Dimension LI
variable {n : ℕ} {r a b x y t : ℝ}


theorem bm (n : ℕ) : ND.Bound (n+1) (E n) := by
  obtain ⟨e,he⟩ := LK.chart_exists n
  exact ND.pull e.symm (MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv he)
    (ND.all_dimensions (Nat.succ_pos _))

theorem scaled (A : Set (E n)) (hr : 0<r) :
    volume.real (r • A) = r^(n+1) * volume.real A := by
  letI : (volume : Measure (E n)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Z n)) (volume : Measure ℝ)
  rw [Measure.real,Measure.addHaar_smul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  simp [E,Z,Space,Module.finrank_prod,abs_of_pos hr,Measure.real]

theorem root_scaled (A : Set (E n)) (hr : 0<r) :
    (volume.real (r • A))^(1/((n+1:ℕ):ℝ)) =
      r * (volume.real A)^(1/((n+1:ℕ):ℝ)) := by
  rw [scaled A hr, Real.mul_rpow (by positivity) measureReal_nonneg,
    one_div,Real.pow_rpow_inv_natCast hr.le (by omega)]

end Planar.LM
