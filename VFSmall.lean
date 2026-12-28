import VFDensity

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Flat
open BP Ref
variable {n k : ℕ} {s c m x y d ε a b : ℝ}

def small (n : ℕ) (s : ℝ) (k : ℕ) (d : ℝ) := ∫ x in Ioc (0:ℝ) d, ref n s x*x^k

theorem T_ratio (s : ℝ) : Tendsto (fun d => T s d / d) (𝓝[>] 0) (𝓝 1) := by
  simpa only [zero_add,T_zero,sub_zero,smul_eq_mul,div_eq_inv_mul,mul_zero,Real.exp_zero]
    using (T_deriv s 0).tendsto_slope_zero_right

theorem power_head {G : ℝ → ℝ} (hg : Continuous G)
    (h : Tendsto (fun y => G y / y^n) (𝓝[>] (0:ℝ)) (𝓝 a)) :
    Tendsto (fun d => (∫ y in Ioc (0:ℝ) d, G y) / d^(n+1)) (𝓝[>] 0) (𝓝 (a/((n:ℝ)+1))) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have ep : 0 < ε/2 := by positivity
  obtain ⟨u,hu,hl⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (Metric.tendsto_nhds.mp h _ ep)
  have hu' : 0 < u := hu
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (show (0:ℝ) ∈ Iio u from hu'))] with d hd hd'
  have hd0 : 0 < d := hd
  have hd1 : d ≤ u := (show d < u from hd').le
  have hh (y : ℝ) (hy : y ∈ Ioc 0 d) :
      (a-ε/2)*y^n ≤ G y ∧ G y ≤ (a+ε/2)*y^n := by
    have h' : Dist.dist (G y / y^n) a < ε/2 := hl (show y ∈ Ioc 0 u from ⟨hy.1,hy.2.trans hd1⟩)
    rw [Real.dist_eq,abs_lt] at h'
    have hp := pow_pos hy.1 n
    exact ⟨(le_div_iff₀ hp).mp (by linarith),(div_le_iff₀ hp).mp (by linarith)⟩
  have hv : (∫ y in Ioc (0:ℝ) d, y^n) = d^(n+1)/((n:ℝ)+1) := by
    rw [← intervalIntegral.integral_of_le hd0.le,integral_pow,zero_pow (by omega : n+1 ≠ 0),sub_zero]

  have hg' := hg.integrableOn_Icc (μ:=volume) (a:=(0:ℝ)) (b:=d) |>.mono_set Ioc_subset_Icc_self
  have hp := ((continuous_id'.pow n).integrableOn_Icc (μ:=volume) (a:=(0:ℝ)) (b:=d) |>.mono_set Ioc_subset_Icc_self)
  have h₁ := setIntegral_mono_on (hp.integrable.const_mul (a-ε/2)) hg' measurableSet_Ioc
    (fun y hy => (hh y hy).1)
  have h₂ := setIntegral_mono_on hg' (hp.integrable.const_mul (a+ε/2)) measurableSet_Ioc
    (fun y hy => (hh y hy).2)
  rw [integral_const_mul,hv] at h₁ h₂
  have hp' := pow_pos hd0 (n+1)
  have hn : 0 < (n:ℝ)+1 := by positivity
  have aux (b : ℝ) : b * (d^(n+1)/((n:ℝ)+1)) / d^(n+1) = b / ((n:ℝ)+1) := by
    field_simp
    ring
  have e₁ := div_le_div_of_nonneg_right h₁ hp'.le
  have e₂ := div_le_div_of_nonneg_right h₂ hp'.le
  rw [aux,sub_div] at e₁
  rw [aux,add_div] at e₂
  have e₃ : ε/2 / ((n:ℝ)+1) < ε := by
    rw [div_lt_iff₀ hn]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [e₁,e₂,e₃]

theorem small_limit (n : ℕ) (s : ℝ) (k : ℕ) :
    Tendsto (fun d => small n s k d / d^(n+1)) (𝓝[>] 0)
      (𝓝 (((0:ℝ)^k / moment n (T s) 0) / ((n:ℝ)+1))) := by
  refine power_head ((p_cont n s).mul (continuous_id'.pow k)) ?_
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := ((hi.neg.rexp.mul ((T_ratio s).pow n)).mul (hi.pow k)).div_const (moment n (T s) 0)
  rw [neg_zero,Real.exp_zero,one_pow,one_mul,one_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t hy
  rw [p_formula,div_pow]
  ring

end Planar.V.Flat
