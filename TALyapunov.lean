import TAThird
import TAScaling

/-! Lyapunov ratios for both arrays of independent exponential
summands, with and without the additional rate-one variable. -/
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace Planar.TA
open Ref
variable {s C : ℕ → ℝ}


private theorem ratio {A : ℕ → Finset ℕ}
    (ha : ∀ n j, j ∈ A n → j ≤ n)
    {V : ℕ → ℝ} (hv : ∀ n, (∑ j ∈ A n, term j (s n)) = V n)
    (hp : ∀ᶠ n in atTop, 0 < V n)
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop)
    (hl : Tendsto (fun n => largest n (s n)/V n) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ j ∈ A n, third j (s n))/(Real.sqrt (V n))^3) atTop (𝓝 0) := by
  have hu := hl.sqrt.const_mul thirdC
  rw [Real.sqrt_zero,mul_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards with n
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun j _ => integral_nonneg fun _ => by positivity
  filter_upwards [admissible hg,hp] with n hn hv'
  have ht : (∑ j ∈ A n, third j (s n)) ≤
      ∑ j ∈ A n, thirdC * Real.sqrt (largest n (s n)) * term j (s n) :=
    Finset.sum_le_sum fun j hj => third_le hn (ha n j hj)
  rw [← Finset.mul_sum,hv] at ht
  refine (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ Real.sqrt (V n)^3)).trans_eq ?_
  have hmax : 0 ≤ largest n (s n) := le_trans zero_le_one (le_max_left _ _)
  rw [Real.sqrt_div hmax,pow_succ,Real.sq_sqrt hv'.le]
  field_simp
  ring

theorem lyapunov (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => (∑ j ∈ Finset.Icc 1 n, third j (s n)) /
      (Real.sqrt (sigma2 n (s n)))^3) atTop (𝓝 0) := by
  exact ratio (A:=fun n => Finset.Icc 1 n) (fun _ _ h => (Finset.mem_Icc.mp h).2)
    (fun _ => rfl) ((variance_large hs hg).eventually (eventually_gt_atTop 0))
    hg (negligible hs hg).1

theorem lyapunov_lifted (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => (∑ j ∈ Finset.Icc 0 n, third j (s n)) /
      (Real.sqrt (sigma2 n (s n)+1))^3) atTop (𝓝 0) := by
  refine ratio (A:=fun n => Finset.Icc 0 n) (fun _ _ h => (Finset.mem_Icc.mp h).2)
    ?_ ?_ hg (negligible hs hg).2
  · intro n
    have he : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    dsimp only
    rw [he,Finset.sum_insert (by simp),add_comm]
    simp [term,sigma2]
  filter_upwards [(variance_large hs hg).eventually (eventually_gt_atTop 0)] with n hn
  exact add_pos hn one_pos

end Planar.TA
