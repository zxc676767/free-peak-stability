import OAHead
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KG LP
variable {A B : Set E} {a b : ℝ}

abbrev μ : Measure Bool := Measure.count

def ray (t m b : ℝ) (hm : 0≤m) (hb : 0≤b) : Chain μ where
  τ i := if i then t else 0
  m i := if i then m else b
  c := 0
  meas := measurable_of_finite _
  nn := Eventually.of_forall (by intro i; split <;> assumption)
  mass := Integrable.of_finite
  moment := Integrable.of_finite

def test (a b : ℝ) (ha : a≤1) (hb : b≤1) : Data μ where
  U := ray (-a/|b|) (max b 0) (1-b) (le_max_right _ _) (sub_nonneg.mpr hb)
  D := ray (-a/|b|) (max (-b) 0) 1 (le_max_right _ _) zero_le_one
  l i := if i then (if b=0 then max (-a) 0 else 0) else 1
  r i := if i then (if b=0 then max a 0 else 0) else 1-a
  il := Integrable.of_finite
  ir := Integrable.of_finite
  nl := Eventually.of_forall (by intro i; split_ifs <;> simp)
  nr := Eventually.of_forall (by intro i; split_ifs <;> simp [ha])

theorem balance (ha : a≤1) (hb : b≤1) : (test a b ha hb).balanced (fun _ => 1) := by
  simp only [Data.balanced,μ,integral_count,Fintype.sum_bool,test,ray]
  rcases lt_trichotomy b 0 with h|rfl|h
  · simp [h.ne,abs_of_neg h,max_eq_right h.le,max_eq_left (neg_nonneg.mpr h.le)]
    constructor <;> linarith
  · rcases le_total a 0 with h|h
    · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
    simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  simp [h.ne',abs_of_pos h,max_eq_left h.le,max_eq_right (neg_nonpos.mpr h.le)]
  constructor

end Planar.OA
