import JSBudget

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


def factor (n : ℕ) (s c : ℝ) := if c=0 then 1 else V.loss n s c/c

theorem factor_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    Tendsto (fun f => factor n s (offsetF s u v f)) (near n s) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp (V.flat_limit hn hs).1 ε hε)
  filter_upwards [near_cross hn hs h,(offset_limit hn hs h).eventually
    (eventually_lt_nhds hb)] with f hf hc
  rw [factor]
  split
  · rwa [dist_self]
  next he => exact hb' (show offsetF s u v f ∈ Ioo 0 b from ⟨hf.2.1.lt_of_ne (Ne.symm he),hc⟩)

theorem factor_eq (hs : 0<1+(n:ℝ)*s) (c : ℝ) :
    factor n s c*c = V.loss n s c := by
  unfold factor
  split
  next h => rw [h,one_mul,V.loss,V.high_zero,ref_avg hs,sub_self]
  next h => exact div_mul_cancel₀ _ h

def proxy (s u v : ℝ) (f : Space n → ℝ) := mass s u v f*gloss s u v f

theorem proxy_offset (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => V.coeff n s*proxy s u v f^(n+1)-V.coeff n s*offsetF s u v f^(n+1))
      =o[near n s] (V.errorV s) := by
  obtain ⟨A,_,hA⟩ := near_bound hn hs h
  have hz := (mass_limit hn hs h).mul (factor_limit hn hs h)
  have ht := ((((hz.pow (n+1)).const_mul (V.coeff n s)).sub_const
    (V.coeff n s)).abs.mul_const (4/V.coeff n s))
  rw [one_mul,one_pow,mul_one,sub_self,abs_zero,zero_mul] at ht
  refine isLittleO_iff.mpr ?_
  intro ε hε
  filter_upwards [hA,near_data n s,near_cross hn hs h,
    ht.eventually (eventually_lt_nhds hε)] with f ha hf hc he
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hf.2.le,proxy,gloss,← factor_eq hs,
    ← mul_assoc (mass s u v f),mul_pow _ (offsetF s u v f),← mul_assoc,
    ← sub_mul,abs_mul,abs_of_nonneg (pow_nonneg hc.2.1 (n+1))]
  refine (mul_le_mul_of_nonneg_left ha.2.2.2 (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he.le hf.2.le

end Planar.JS
