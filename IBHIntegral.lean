import IBFResult
import IDBInt
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IBH
open Dimension NP YH IDB
variable {n : ℕ} {K : Set (Space n)} {p : Space n} {s : ℝ}
  {r b v : Dual n → ℝ}

theorem slope_int (hn : 1<n) : Integrable (IDB.slope n) (IBF.radial n) := by
  haveI := IBF.radial_probability hn
  refine (integrable_const (IDB.slope n 1)).mono'
    (show Continuous (IDB.slope n) by unfold IDB.slope; fun_prop).aestronglyMeasurable ?_
  filter_upwards [IBF.radial_ae n] with x hx
  have hp := (slope_strict hn) hx.1
  rw [show IDB.slope n 0 = 0 by simp [IDB.slope]] at hp
  rw [Real.norm_eq_abs,abs_of_pos hp]
  exact (slope_strict hn).monotone hx.2.le

theorem radial_cost (hn : 1<n) (s r b v : ℝ) :
    (∫ x, fee n s r (b+IDB.slope n x*v-q n s*r) ∂IBF.radial n) =
      cost n s 0 r b v := by
  have hm : Measurable (fun x => ENNReal.ofReal (den n x)) := by
    unfold den
    fun_prop
  have he : IBF.radial n = ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
      (fun x => ENNReal.ofReal (den n x)) := by
    simp only [IBF.radial,den,Nat.cast_sub (by omega : 1≤n),Nat.cast_one,
      restrict_Ioo_eq_restrict_Ioc]
  rw [he,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),cost]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp only [ENNReal.toReal_ofReal (strict_den hn hx.1).le,smul_eq_mul,cutCost,
      zero_mul,add_zero]

def test (n : ℕ) (s : ℝ) (r b v : Dual n → ℝ) (z : Dual n × ℝ) :=
  fee n s (r z.1) (b z.1 + IDB.slope n z.2 * v z.1 - q n s * r z.1)

theorem test_int {ν : Measure (Dual n)} [IsFiniteMeasure ν]
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hr : Integrable r ν) (hb : Integrable b ν) (hv : Integrable v ν) :
    Integrable (test n s r b v) (ν.prod (IBF.radial n)) := by
  haveI := IBF.radial_probability hn
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) (IBF.radial n) := integrable_const _
  have hr' : Integrable (fun z : Dual n × ℝ => r z.1) (ν.prod (IBF.radial n)) := by
    simpa only [mul_one] using hr.mul_prod h1
  have hb' : Integrable (fun z : Dual n × ℝ => b z.1) (ν.prod (IBF.radial n)) := by
    simpa only [mul_one] using hb.mul_prod h1
  have hv' : Integrable (fun z : Dual n × ℝ => IDB.slope n z.2 * v z.1) (ν.prod (IBF.radial n)) := by
    simpa only [mul_comm] using hv.mul_prod (slope_int hn)
  exact fee_int (by omega : 0<n) hs hr' ((hb'.add hv').sub (hr'.const_mul (q n s)))

theorem model_cost {ν : Measure (Dual n)} [IsFiniteMeasure ν]
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hr : Integrable r ν) (hb : Integrable b ν) (hv : Integrable v ν) :
    (∫ z, test n s r b v z ∂ν.prod (IBF.radial n)) =
      ∫ m, cost n s 0 (r m) (b m) (v m) ∂ν := by
  haveI := IBF.radial_probability hn
  rw [integral_prod _ (test_int hn hs hr hb hv)]
  exact integral_congr_ae (Eventually.of_forall (fun m => radial_cost hn s (r m) (b m) (v m)))

end Planar.IBH
