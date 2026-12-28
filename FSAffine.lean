import FSBudget
import FSWeights

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

def intercept (s α : ℝ) (A : ℝ → ℝ) := α + ∫ u in I, FSH.base s (A u)
def slope (s β : ℝ) (A : ℝ → ℝ) := β + ∫ u in I, FSH.slope s (A u)
def factor (s : ℝ) := (1+s)*Real.exp (2+(1+s))

variable (h : Mix s R α β A) (hs : 0 < 1+s)
include h hs

theorem Mix.int_base : IntegrableOn (fun u => FSH.base s (A u)) I := by
  refine (h.mass hs).1.mono' ((FSH.base_meas s).comp h.meas).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (FSH.base_nn hs (h.nn u)),← weights hs (h.nn u)]
  exact le_add_of_nonneg_right (div_nonneg (FSH.slope_nn hs (h.nn _)) hs.le)

theorem Mix.int_slope : IntegrableOn (fun u => FSH.slope s (A u)/(1+s)) I := by
  refine (h.mass hs).1.mono'
    (((FSH.slope_meas s).comp h.meas).div_const _).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (div_nonneg (FSH.slope_nn hs (h.nn u)) hs.le),← weights hs (h.nn u)]
  exact le_add_of_nonneg_left (FSH.base_nn hs (h.nn _))

theorem Mix.int_slope' : IntegrableOn (fun u => FSH.slope s (A u)) I := by
  simpa only [div_mul_cancel₀ _ hs.ne'] using (h.int_slope hs).mul_const (1+s)

theorem Mix.param :
    0 ≤ intercept s α A ∧ 0 ≤ slope s β A ∧ 0 ≤ FS.cost s R ∧
    intercept s α A + slope s β A/(1+s) = FS.raw s R 0 ∧
    intercept s α A ≤ FS.bias s R + factor s * FS.cost s R := by
  refine ⟨add_nonneg h.na (integral_nonneg fun _ => FSH.base_nn hs (h.nn _)),
    add_nonneg h.nb (integral_nonneg fun _ => FSH.slope_nn hs (h.nn _)),?_,?_,?_⟩
  · rw [(h.cost hs).2]
    exact integral_nonneg fun _ => by positivity
  · rw [intercept,slope,add_div,add_add_add_comm,← integral_div,
      ← integral_add (h.int_base hs) (h.int_slope hs),(h.mass hs).2]
    simp_rw [weights hs (h.nn _)]
  rw [intercept,(h.bias hs).2,(h.cost hs).2,add_assoc,← integral_const_mul,
    ← integral_add (h.bias hs).1 ((h.cost hs).1.const_mul (factor s))]
  exact add_le_add_left (integral_mono (h.int_base hs) ((h.bias hs).1.add
    ((h.cost hs).1.const_mul (factor s))) (fun u => weights_le hs (h.nn u))) _

end Planar.FS
