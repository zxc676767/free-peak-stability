import JHWeak
import JHRaw
import TSDCT
import QFContinuous

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


def cut (n : ℕ) (t : ℝ) := (n:ℝ)+Real.sqrt n*t
def below (n : ℕ) (t : ℝ) := ((raw n) {z | S n z ≤ cut n t})⁻¹ • (raw n).restrict {z | S n z ≤ cut n t}
def normalBelow (t : ℝ) := HR.given QE.normal (Iic t)
def h (t : ℝ) := TG.G t / TG.H t
def w (t : ℝ) := 1 - (t+h t) * h t
def wn (n : ℕ) (t : ℝ) := BP.var n (BP.low 0 (cut n t)) / n
def hnDrop (n : ℕ) (t : ℝ) := QF.dropMean n (cut n t) / Real.sqrt n

theorem phi_pos (t : ℝ) : 0 < QC.Phi t :=
  (QC.Phi_bounds (t-1)).1.trans_lt (QS.Phi_inc (by linarith : t-1<t))

theorem H_pos (t : ℝ) : 0 < TG.H t :=
  by simpa only [zero_mul] using (lt_div_iff₀ TG.K_pos).mp (phi_pos t)

theorem cut_pos (t : ℝ) : ∀ᶠ n in atTop, 0 < cut n t := by
  have ht := QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop (-t)),eventually_gt_atTop 0] with n ht' hn
  have hp := mul_pos (by positivity : 0 < Real.sqrt (n:ℝ)) (sub_pos.mpr ht')
  simp only [Function.comp_apply,sub_neg_eq_add,mul_add,Real.mul_self_sqrt (Nat.cast_nonneg n)]
    at hp
  exact hp

theorem cut_iff (hn : 0 < n) (t : ℝ) (z : Vec n) :
    U n z ≤ t ↔ S n z ≤ cut n t := by
  rw [U,div_le_iff₀ (by positivity),sub_le_iff_le_add,mul_comm,cut,add_comm]

theorem below_map (hn : 0 < n) (ha : 0 < cut n t) :
    (below n t).map (S n) = HR.kernelLaw (n-1) (Ioc 0 (cut n t)) (HD.G (n-1) (cut n t)) := by
  rw [← (HR.gamma_low (n-1) ha).2,HR.given,← S_gammaSucc hn,
    Measure.restrict_map (S_meas n) measurableSet_Iic,Measure.map_apply (S_meas n) measurableSet_Iic,
    below,Measure.map_smul]
  rfl

theorem below_raw (hn : 0 < n) (ha : 0 < cut n t) (j : ℕ) :
    Integrable (fun z => S n z ^ j) (below n t) ∧
    (∫ z, S n z ^ j ∂below n t) = HD.G (n-1+j) (cut n t) / HD.G (n-1) (cut n t) := by
  have ht := HR.kernel_moment j (n-1) (A:=Ioc 0 (cut n t)) measurableSet_Ioc Ioc_subset_Ioi_self
    (HD.G_pos (n-1) ha)
  have hh : Measurable (fun t : ℝ => t^j) := measurable_id.pow_const _
  rw [← below_map hn ha,integrable_map_measure hh.aestronglyMeasurable (S_meas n).aemeasurable,
    integral_map (S_meas n).aemeasurable hh.aestronglyMeasurable] at ht
  exact ht

theorem below_prob (hn : 0 < n) (ha : 0 < cut n t) : IsProbabilityMeasure (below n t) := by
  have hp : 0 < F n (cut n t) := by
    rw [F_eq hn ha]
    exact div_pos (HD.G_pos _ ha) (by positivity)
  constructor
  rw [below,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel _ (measure_ne_top _ _)]
  exact ne_of_apply_ne ENNReal.toReal (by rw [ENNReal.toReal_zero];exact hp.ne')

end Planar.JH
