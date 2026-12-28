import JHBase
import HRGamma
import BPNormalizer
import BLGauges

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem S_cube (n : ℕ) : (raw n).map (S n) = (Center.cube n).map (Center.W n 0) := by
  have h : S n = Center.W n 0 ∘ QL.unif n := by
    ext x
    simp [QL.unif,Center.W,Center.rate,S]
  rw [h,← Measure.map_map (Center.W_measurable n 0) (QL.unif_cont _).measurable,
    raw,QL.unif_map]

theorem S_gamma (hn : 0 < n) : (raw n).map (S n) = BP.U_law n 0 := by
  rw [S_cube,← BP.U_law_eq hn (by simp)]
  simp [Ref.T]

theorem S_gammaSucc (hn : 0 < n) : (raw n).map (S n) = HR.gammaSucc (n-1) := by
  have ht := BP.U_density hn (s:=0) (by simp)
  simp only [Ref.T,if_true] at ht
  rw [S_cube,ht,HR.gammaSucc,HR.kernelLaw,show BP.interval 0 = Ioi 0 by ext;simp [BP.interval]]
  have hn' : n.factorial = n*(n-1).factorial := by
    cases n with
    | zero => omega
    | succ n => exact Nat.factorial_succ n
  rw [BL.linear_moment,hn',Nat.cast_mul]
  congr 1
  ext x
  simp only [HD.w,BP.psi,BP.time,if_true]
  congr 1
  field_simp
  ring

theorem F_eq (hn : 0 < n) (ha : 0 < a) : F n a = HD.F n a := by
  have ht := (HR.gamma_low (n-1) ha).1
  rw [Nat.sub_add_cancel hn] at ht
  have he : (raw n) {z | S n z ≤ a} = ENNReal.ofReal (HD.F n a) := by
    rw [← ht,← S_gammaSucc hn,Measure.map_apply (S_meas n) measurableSet_Iic];rfl
  rw [F,Measure.real,he,ENNReal.toReal_ofReal]
  exact div_nonneg (HD.G_pos _ ha).le (by positivity)

theorem F_pos (hn : 0 < n) : 0 < F n n := by
  have hp : (0:ℝ)<n := by positivity
  rw [F_eq hn hp]
  exact div_pos (HD.G_pos _ hp) (by positivity)

theorem d_pos (hn : 0 < n) : 0 < d n := QF.dropMean_pos hn (by positivity)

theorem d_formula (hn : 0 < n) :
    d n = (n:ℝ)^n * Real.exp (-n) / (((n-1).factorial:ℝ)*F n n) := by
  rw [F_eq hn (by positivity)]
  exact (HD.low_formula hn (a:=n) (by positivity)).1

theorem d_le (hn : 0 < n) : d n ≤ Real.sqrt n := by
  have h := QF.width_bound hn (a:=n) (by positivity)
  rw [QF.width_eq,sub_self,zero_add,← sq] at h
  exact Real.le_sqrt_of_sq_le h

theorem cond_prob (hn : 0 < n) : IsProbabilityMeasure (cond n) := by
  have h := F_pos hn
  constructor
  rw [cond,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  have e : (raw n) {z | S n z ≤ n} = ENNReal.ofReal (F n n) := by
    rw [F,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [e,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top]

end Planar.JH
