import IDBEqual
import IDBConvex
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDB
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e : ℝ}

theorem reflected (n : ℕ) (s c r b v : ℝ) :
    cost n s (-c) (-r) (-b) (-v) = cost n s c r b v := by
  unfold cost
  apply integral_congr_ae
  filter_upwards with ξ
  rw [cutCost,cutCost,show -b+slope n ξ * -v-q n s * -r =
    -(b+slope n ξ*v-q n s*r) by ring,fee_neg,neg_mul_neg]

def Formula (n : ℕ) (s : ℝ) := ∀ r h : ℝ,
  (∫ ξ in Ioc (0:ℝ) 1, ((n:ℝ)-1)*ξ^(n-2)*
    fee n s r ((n:ℝ)/((n:ℝ)-1)*ξ*(h+q n s*r)-q n s*r)) =
  fee (n-1) (s/(1+s)) (factor n s*r) h

theorem uncharge (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (c r b v : ℝ) :
    cost n s c r b v =
      (∫ ξ in Ioc (0:ℝ) 1, den n ξ*fee n s r (b+slope n ξ*v-q n s*r)) +
       c*(b+v-q n s*r) := by
  have hd := den_int n
  have hm : IntegrableOn (fun ξ => den n ξ*slope n ξ) (Ioc (0:ℝ) 1) :=
    (show Continuous (fun ξ => den n ξ*slope n ξ) by
      unfold den slope;fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let U := fun ξ => den n ξ * b + den n ξ*slope n ξ*v - den n ξ*(q n s*r)
  have hu : IntegrableOn U (Ioc 0 1) :=
    ((hd.mul_const _).add (hm.mul_const _)).sub (hd.mul_const _)
  have hmass : (∫ ξ in Ioc 0 1, U ξ)=b+v-q n s*r := by
    unfold U
    have hh : IntegrableOn (fun ξ => den n ξ * b + den n ξ*slope n ξ*v) (Ioc 0 1) :=
      (hd.mul_const _).add (hm.mul_const _)
    rw [integral_sub hh (hd.mul_const _),integral_add (hd.mul_const _) (hm.mul_const _),
      integral_mul_const,integral_mul_const,integral_mul_const,mass hn,moment hn,
      one_mul,one_mul,one_mul]
  rw [←sub_eq_iff_eq_add,←hmass,←integral_const_mul,cost,
    ←integral_sub (int_cost hn hs c r b v) (hu.const_mul _)]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold U cutCost
  ring

theorem pure (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hF : Formula n s)
    (hc : c∈Ioo (-1:ℝ) 1) (hr : 0≤r) (v : ℝ) :
    r*priceStar n s c ≤ cost n s c r 0 v ∧
      (cost n s c r 0 v = r*priceStar n s c ↔ v=r*aStar n s c) := by
  have hu := hF r (v-q n s*r)
  rw [sub_add_cancel] at hu
  rw [uncharge hn hs]
  simp only [zero_add]
  unfold den slope
  rw [hu,priceStar,aStar,←eq_sub_iff_add_eq,mul_left_comm r,mul_left_comm r (factor n s) (a _ _ _),←mul_assoc (factor n s) r]
  have h₁ := fee_le (by omega) (reduced_pos hn hs) hc
    (mul_nonneg (factor_pos hn hs).le hr) (v-q n s*r)
  constructor
  · linarith only [h₁]
  · rw [fee_eq (by omega) (reduced_pos hn hs) hc
      (mul_nonneg (factor_pos hn hs).le hr)]
    constructor <;> intro he <;> linarith only [he,congrArg (fun y => y*r) (mean_eq hn hs)]

end Planar.IDB
