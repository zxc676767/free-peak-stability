import IDBBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDB
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e : ℝ}

theorem fee_mix (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (r u v : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    fee n s r ((1-t)*u+t*v) ≤ (1-t)*fee n s r u+t*fee n s r v := by
  have hp := sub_nonneg.mpr ht.2
  have h₁ := fee_height_int (by omega) hs r u
  have h₂ := fee_height_int (by omega) hs r v
  apply le_of_mul_le_mul_right _ (FG.J_pos hs)
  rw [add_mul,mul_assoc,mul_assoc t,←fee_integral hs,←fee_integral hs,
    ←fee_integral hs,←integral_const_mul,←integral_const_mul t,
    ←integral_add (h₁.const_mul _) (h₂.const_mul _)]
  apply integral_mono_ae (fee_height_int (by omega) hs _ _)
    ((h₁.const_mul _).add (h₂.const_mul _))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simp only [Pi.add_apply]
  generalize ((T s y)⁻¹-q n s)*r=z
  rw [show z-((1-t)*u+t*v)=(1-t)*(z-u)+t*(z-v) by ring,
    mul_left_comm (1-t),mul_left_comm t (XT.w n s y),←mul_add]
  apply mul_le_mul_of_nonneg_left _ (XT.w_pos n s hy).le
  simpa only [abs_mul,abs_of_nonneg hp,abs_of_nonneg ht.1] using
    abs_add_le ((1-t)*(z-u)) (t*(z-v))

theorem mix (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (c r b v e : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    cost n s c r ((1-t)*b+t*e) ((1-t)*v) ≤
      (1-t)*cost n s c r b v+t*cost n s c r e 0 := by
  unfold cost
  have hl := int_cost hn hs c r b v
  have hr := int_cost hn hs c r e 0
  rw [←integral_const_mul,←integral_const_mul t,←integral_add (hl.const_mul _) (hr.const_mul _)]
  apply integral_mono_ae (int_cost hn hs _ _ _ _) ((hl.const_mul _).add (hr.const_mul _))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
  simp only [Pi.add_apply,mul_zero,add_zero]
  rw [mul_left_comm (1-t) (den n ξ),mul_left_comm t (den n ξ),←mul_add]
  apply mul_le_mul_of_nonneg_left _ (strict_den hn hξ.1).le
  unfold cutCost
  rw [show (1-t)*b+t*e+slope n ξ*((1-t)*v)-q n s*r =
    (1-t)*(b+slope n ξ*v-q n s*r)+t*(e-q n s*r) by ring]
  linarith only [fee_mix hn hs r (b+slope n ξ*v-q n s*r) (e-q n s*r) ht]
end Planar.IDB
