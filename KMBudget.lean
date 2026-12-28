import KMSum

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ B γ η : ℝ} {z : E}

theorem price_total (η : ℝ) (z : E) :
    ∑ i : Face, weight i * (priceAt i * rate i η z) = 6*Warp.V*numerator := by
  have hc := prices_cancel 1 η (z 2) (z 1) (z 0)
  rw [mul_one] at hc
  refine Eq.trans ?_ hc
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three,Fin.sum_univ_three]
  simp [weight,priceAt,rate,outer,total,dx,dy,dz]
  ring

def budget (B : ℝ) (w : Face → ℝ) (p : ℝ) :=
  ∑ i : Face, (|weight i-w i| * |priceAt i| * B + w i*p)

theorem budget_total (hm : Bounded B η z) (w : Face → ℝ) (p : ℝ) :
    6*Warp.V*numerator - budget B w p ≤
      ∑ i : Face, w i * (priceAt i * rate i η z - p) := by
  rw [← price_total η z,budget,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : (weight i-w i)*priceAt i*rate i η z ≤ |weight i-w i| * |priceAt i| * B := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hm.rates i) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  linarith only [h]

theorem budget_cont (B : ℝ) :
    Continuous (fun q : (Face → ℝ) × ℝ => budget B q.1 q.2) := by
  unfold budget
  fun_prop

theorem budget_zero (B : ℝ) : budget B weight 0 = 0 := by
  simp [budget]

end Planar.JW.Patch
