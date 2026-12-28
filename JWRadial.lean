import JWGamma

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
open Real

theorem pdf_int (n : ℕ) : IntegrableOn (pdf n) (Ioi 0) := by
  have h := BP.ref_int (n:=n) (s:=0) (by simp) (Nat.zero_le 2)
  simpa [Ref.T,pdf,mul_comm] using h.div_const (n.factorial:ℝ)

theorem pdf_mass (n : ℕ) : (∫ t in Ioi (0:ℝ), pdf n t) = 1 := by
  have h := BP.ref_mass (n:=n) (s:=0) (by simp)
  simp only [BP.moment,T,if_true,pow_zero,mul_one,normC,mul_zero,add_zero,
    Finset.prod_const_one] at h
  rw [← h,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  unfold pdf
  ring

/-- For a ray coordinate s with density n*s^(n-1), cut off at t*s ≤ x. -/
def radial (n : ℕ) (x t : ℝ) := min 1 (x/t) ^ n

theorem radial_eq (n : ℕ) (_hx : 0 < x) (ht : 0 < t) :
    pdf n t * radial n x t =
      (Ioc (0:ℝ) x).indicator (pdf n) t +
      (Ioi x).indicator (fun z => x^n / n.factorial * exp (-z)) t := by
  rcases le_or_gt t x with h|h
  · rw [radial,min_eq_left ((one_le_div ht).mpr h),one_pow,mul_one,
      indicator_of_mem (show t ∈ Ioc 0 x from ⟨ht,h⟩),indicator_of_not_mem
        (show t ∉ Ioi x from not_lt.mpr h),add_zero]
  · rw [radial,min_eq_right ((div_le_one ht).mpr h.le),div_pow,
      indicator_of_not_mem (show t ∉ Ioc 0 x from fun k => not_le.mpr h k.2),
      indicator_of_mem (show t ∈ Ioi x from h),zero_add,pdf]
    field_simp
    ring

theorem radial_mass (n : ℕ) (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), pdf n t * radial n x t) = cdf n x + pdf n x := by
  have hi := (pdf_int n).mono_set (Ioc_subset_Ioi_self (a:=(0:ℝ)) (b:=x))
  have he : IntegrableOn (fun t => x^n / n.factorial * exp (-t)) (Ioi x) :=
    (integrableOn_exp_neg_Ioi x).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => radial_eq n hx ht),
    integral_add (hi.integrable_indicator measurableSet_Ioc).integrableOn
      (he.integrable_indicator measurableSet_Ioi).integrableOn,
    setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi hx.le),integral_const_mul,integral_exp_neg_Ioi]
  unfold cdf pdf
  ring
end Planar.JW
