import ICZBase
import YJResult
import YFExact
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDB
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e : ℝ}

def slope (n : ℕ) (ξ : ℝ) := ((n:ℝ)/((n:ℝ)-1))*ξ
def den (n : ℕ) (ξ : ℝ) := ((n:ℝ)-1)*ξ^(n-2)
def cutCost (n : ℕ) (s c r u : ℝ) := fee n s r (u-q n s*r) + c*(u-q n s*r)
def cost (n : ℕ) (s c r b v : ℝ) :=
  ∫ ξ in Ioc (0:ℝ) 1, den n ξ * cutCost n s c r (b+slope n ξ*v)

theorem strict_den (hn : 1<n) {ξ : ℝ} (hx : 0<ξ) : 0<den n ξ :=
  mul_pos (sub_pos.mpr (by exact_mod_cast hn)) (pow_pos hx _)

theorem slope_strict (hn : 1<n) : StrictMono (slope n) :=
  fun _ _ he => mul_lt_mul_of_pos_left he
    (div_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hn)))

theorem mass (hn : 1<n) : (∫ ξ in Ioc (0:ℝ) 1, den n ξ)=1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤n from hn)
  have ha : 2+m-2=m := by omega
  unfold den
  rw [ha,integral_const_mul,←intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp only [one_pow,zero_pow (by omega : m+1≠0),sub_zero,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  ring

theorem moment (hn : 1<n) : (∫ ξ in Ioc (0:ℝ) 1, den n ξ * slope n ξ)=1 := by
  have hp : (1:ℝ)<n := by exact_mod_cast hn
  have ht : (fun ξ => den n ξ * slope n ξ) = (fun ξ => (n:ℝ)*ξ^(n-1)) := by
    ext ξ
    rw [den,slope,show n-1=n-2+1 by omega,pow_succ]
    have hu := sub_pos.mpr hp
    field_simp
    ring
  rw [ht,integral_const_mul,←intervalIntegral.integral_of_le zero_le_one,integral_pow,
    show n-1+1=n by omega,one_pow,zero_pow (by omega : n≠0),sub_zero]
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one,sub_add_cancel]
  field_simp

theorem cut_cont (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (c r : ℝ) :
    Continuous (cutCost n s c r) := by
  have ha (u v : ℝ) := YF.fee_lipschitz (by omega) hs r u v
  have hc : Continuous (fee n s r) := by
    apply Metric.continuous_iff.mpr
    intro x ε hε
    refine ⟨ε,hε,fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hb := ha x y
    rw [abs_sub_comm] at hb
    exact abs_lt.mpr ⟨by linarith only [hb,hy],by linarith only [ha y x,hy]⟩
  unfold cutCost
  fun_prop

theorem den_int (n : ℕ) : IntegrableOn (den n) (Ioc (0:ℝ) 1) :=
  (show Continuous (den n) by unfold den;fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem int_cost (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (c r b v : ℝ) :
    IntegrableOn (fun ξ => den n ξ * cutCost n s c r (b+slope n ξ*v)) (Ioc (0:ℝ) 1) := by
  have hc := cut_cont hn hs c r
  refine Continuous.integrableOn_Icc (f:=fun ξ => den n ξ * cutCost n s c r (b+slope n ξ*v))
    ?_ |>.mono_set Ioc_subset_Icc_self
  unfold den slope
  fun_prop

theorem const_cost (hn : 1<n) (s c r b : ℝ) :
    cost n s c r b 0 = cutCost n s c r b := by
  simp only [cost,mul_zero,add_zero,integral_mul_const,mass hn,one_mul]
end Planar.IDB
