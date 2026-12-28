import BBYRay
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


def loss (n : ℕ) (s t x : ℝ) := |(x-q n s)*1-(slope n t-q n s)|

theorem slice (hn : 1<n) (ht : 0<t) (s : ℝ) (hy : 0<y) :
    (∫ ξ in Ioc (0:ℝ) 1, kernel n s (loss n s t) ξ y) =
      w n s y*cone n t (T s y)⁻¹ := by
  rw [←ray hn ht (inv_pos.mpr (T_pos s hy)),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ξ hξ
  change kernel n s (fun x => |(x-q n s)*1-(slope n t-q n s)|) ξ y =
    w n s y * |line n t (T s y)⁻¹ ξ|
  have hp := sub_pos.mpr (show (1:ℝ)<n by exact_mod_cast hn)
  have hz := hξ.1
  have h₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have he : ((T s y)⁻¹-q n s)*1-((n:ℝ)/((n:ℝ)-1)*ξ*(slope n t-q n s+q n s*1)-q n s*1)
      = (T s y)⁻¹ - t*ξ := by
    rw [slope]
    field_simp
    ring
  rw [←fee_kernel hn s 1 (slope n t-q n s) hξ.1 hy,he,line,abs_mul,
    abs_of_nonneg (by positivity : 0≤((n:ℝ)-1)*ξ^(n-2))]
  ring

theorem cone_int (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (ht : 0<t) :
    IntegrableOn (fun y => w n s y*cone n t (T s y)⁻¹) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ), w n s y*cone n t (T s y)⁻¹) =
      fee (n-1) (s/(1+s)) (factor n s) (slope n t-q n s)*FG.J n s 0 := by
  have hi := kernel_integrable hn hs (φ:=loss n s t) (by unfold loss;fun_prop)
    (deviation_bound (q n s) 1 (slope n t-q n s))
  have h := normalized_fee hn hs 1 (slope n t-q n s)
  rw [mul_one,ICZ.star,div_eq_iff (FG.J_pos hs).ne'] at h
  constructor
  · refine hi.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact slice hn ht s hy
  rw [←h]
  change _ = raw n s (loss n s t)
  rw [raw,integral_integral_swap hi]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hy => (slice hn ht s hy).symm)

end Planar.BBY
