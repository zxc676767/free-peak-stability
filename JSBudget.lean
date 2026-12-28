import JSSharp

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


def rate (n : ℕ) (s c : ℝ) := if c=0 then V.coeff n s else V.gap n s c/c^(n+1)

theorem rate_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    Tendsto (fun f => rate n s (offsetF s u v f)) (near n s) (𝓝 (V.coeff n s)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp (V.flat_limit hn hs).2.1 ε hε)
  filter_upwards [near_cross hn hs h,(offset_limit hn hs h).eventually
    (eventually_lt_nhds hb)] with f hf hc
  rw [rate]
  split
  · rwa [dist_self]
  next he => exact hb' (show offsetF s u v f ∈ Ioo 0 b from ⟨hf.2.1.lt_of_ne (Ne.symm he),hc⟩)

theorem rate_eq (hs : 0<1+(n:ℝ)*s) (c : ℝ) :
    rate n s c*c^(n+1) = V.gap n s c := by
  unfold rate
  split
  next h => rw [h,zero_pow (Nat.succ_ne_zero _),mul_zero,V.gap_zero hs]
  next h => exact div_mul_cancel₀ _ (pow_ne_zero _ h)

theorem correction (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => V.coeff n s*offsetF s u v f^(n+1)-mass s u v f*ggap s u v f)
      =o[near n s] (V.errorV s) := by
  obtain ⟨A,_,hA⟩ := near_bound hn hs h
  have hz := (mass_limit hn hs h).mul (rate_limit hn hs h)
  have ht := (hz.const_sub (V.coeff n s)).abs.mul_const (4/V.coeff n s)
  rw [one_mul,sub_self,abs_zero,zero_mul] at ht
  refine isLittleO_iff.mpr ?_
  intro ε hε
  filter_upwards [hA,near_data n s,near_cross hn hs h,
    ht.eventually (eventually_lt_nhds hε)] with f ha hf hc he
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hf.2.le,ggap,← rate_eq hs,
    ← mul_assoc (mass s u v f),← sub_mul,abs_mul,
    abs_of_nonneg (pow_nonneg hc.2.1 (n+1))]
  refine (mul_le_mul_of_nonneg_left ha.2.2.2 (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he.le hf.2.le

/-- The leading variance deficit splits into scalar curvature and
flat-profile truncation costs on the full law filter. -/
theorem budget (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => mismatch s u v f+V.coeff n s*offsetF s u v f^(n+1)-V.errorV s f)
      =o[near n s] (V.errorV s) := by
  apply ((sharp hn hs h).add (correction hn hs h)).congr_left
  intro f
  ring

end Planar.JS
