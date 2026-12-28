import QPUniform
import QFWidth

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


def S (k : ℕ) (z : Vec k) := ∑ i, z i
def F (n : ℕ) (x : ℝ) := (raw n).real {z | S n z ≤ x}
def d (n : ℕ) := QF.dropMean n n
def δ (n : ℕ) := (d n + d n ^ 2)/n
def cond (n : ℕ) := (ENNReal.ofReal (F n n))⁻¹ • (raw n).restrict {z | S n z ≤ n}
def U (n : ℕ) (z : Vec n) := (S n z - n) / Real.sqrt n
def centered (n : ℕ) (z : Vec n) := S n z - ((n:ℝ)-d n)

theorem S_meas (n : ℕ) : Measurable (S n) := by unfold S;fun_prop
theorem U_meas (n : ℕ) : Measurable (U n) := ((S_meas n).sub measurable_const).div_const _
theorem centered_meas (n : ℕ) : Measurable (centered n) := (S_meas n).sub measurable_const

end Planar.JH
