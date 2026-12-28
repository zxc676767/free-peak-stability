import BAHCap

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAH
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v y B C t : ℝ} {f g : Space n → ℝ}
  {F G : ℕ → Space n → ℝ} {τ : ℕ → ℝ} {L : ℝ → ℝ} {j : ℕ}

/-- Only an upper bound is needed for the part of the comparison law above the peak. -/
def ClockBound (s u v : ℝ) (F : ℕ → Space n → ℝ) (τ : ℕ → ℝ) (B : ℝ) :=
  ∀ᶠ j in atTop, T (-s) (τ j)-offsetF s u v (F j) ≤ B*rate s F j

theorem clock_of_limit {a : ℝ} (hf : Tendsto F atTop (near n s))
    (ht : Tendsto (fun j => (T (-s) (τ j)-offsetF s u v (F j))/rate s F j)
      atTop (𝓝 a)) : ClockBound s u v F τ (a+1) := by
  filter_upwards [rate_pos hf,ht.eventually_lt_const (lt_add_one a)] with j hd hu
  exact ((div_lt_iff₀ hd).mp hu).le

private theorem power_control {x c b e k : ℝ}
    (hn : 0<n) (hx : 0≤x) (hk : 0≤k) (hb : 0≤b) (he : 0<e) (he' : e≤1)
    (hl : x-c≤b*e) (hu : c^(n+1)≤k*e^2) :
    x^(n+1)≤(2^(n+1)*k+(2*b)^(n+1))*e^2 := by
  rw [add_mul]
  rcases le_total x (2*c) with h|h
  · refine (pow_le_pow_left₀ hx h _).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hv : e^(n+1)≤e^2 := by
    rw [show n+1=2+(n-1) by omega,pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ he.le he')
  have h₁ : x≤2*b*e := by linarith only [h,hl]
  refine (pow_le_pow_left₀ hx h₁ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

/-- Uniform order-deficit cap mass, even when the fitted clocks can be negative. -/
theorem cap_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s)) (ht : ClockBound s u v F τ B) :
    ∃ C>0, ∀ᶠ j in atTop, |V.Flat.small n s 0 (τ j)|≤C*(rate s F j)^2 := by
  let m := (1 / BP.moment n (T s) 0) / ((n:ℝ)+1)
  obtain ⟨d,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((V.Free.lost_limit n s).abs.eventually_lt_const (lt_add_one |m|))
  obtain ⟨_,_,hb⟩ := JS.near_bound hn hs h
  have hv := rate_limit hf
  have hp := ((offset_limit hn hs h).comp hf).add (hv.const_mul B)
  rw [mul_zero,add_zero] at hp
  let k := 4/V.coeff n s
  have hk : 0<k := div_pos (by norm_num) (V.coeff_pos hn hs)
  refine ⟨(|m|+1)*(2^(n+1)*k+(2*|B|)^(n+1)),by positivity,?_⟩
  filter_upwards [hf.eventually hb,hf.eventually (near_data n s),ht,rate_pos hf,
    hp.eventually_lt_const hd,hv.eventually_lt_const zero_lt_one] with j hj hi hu he hc he'
  rcases le_or_gt (τ j) 0 with hτ | hτ
  · rw [V.Flat.small,Ioc_eq_empty_of_le hτ,setIntegral_empty,abs_zero]
    positivity
  have hd' : (rate s F j)^2=V.errorV s (F j) := Real.sq_sqrt hi.2.le
  have hu₁ : (offsetF s u v (F j))^(n+1) ≤ k*(rate s F j)^2 := by
    rw [hd']
    exact hj.2.2.2
  have hz := T_pos (-s) hτ
  have hc' : T (-s) (τ j)<d := by
    change offsetF s u v (F j) + B * rate s F j < d at hc
    linarith only [hu,hc]
  have hw : |V.Free.lost n s (T (-s) (τ j)) / T (-s) (τ j)^(n+1)| < |m|+1 :=
    hh (show T (-s) (τ j)∈Ioo 0 d from ⟨hz,hc'⟩)
  rw [V.Free.lost,BP.time_T,abs_div,abs_of_pos (pow_pos hz _),div_lt_iff₀ (pow_pos hz _)] at hw
  rw [mul_assoc (|m|+1)]
  exact hw.le.trans (mul_le_mul_of_nonneg_left
    (power_control hn hz.le hk.le (abs_nonneg B) he he'.le
      (hu.trans (mul_le_mul_of_nonneg_right (le_abs_self B) he.le)) hu₁) (by positivity))

theorem actual_cap_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hg : Fit s f g t)
    (hx : Cross s u v (profile s f) (secant s u v f)) :
    (∫ y in Iic (0:ℝ), HI.gap (M f) f g y) = V.Flat.small n s 0 t := by
  rw [← cap_eq (u:=u) (v:=v) hn hs hg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae (NA.gap_bound hn hf hx hg.1)]
    with y hy he
  rw [penalty,indicator_of_not_mem (show y∉Ioi (0:ℝ) from fun h' => (not_lt.mpr (show y≤0 from hy)) h'),
    abs_nonpos_iff,sub_eq_zero] at he
  exact he.symm

theorem cap_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s)) (ht : ClockBound s u v F τ B)
    (hg : ∀ᶠ j in atTop, Fit s (F j) (G j) (τ j)) :
    Tendsto (fun j => (∫ y in Iic (0:ℝ), HI.gap (M (F j)) (F j) (G j) y)/rate s F j)
      atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := cap_bound hn hs h hf ht
  have h₀ := (rate_limit hf).const_mul C
  rw [mul_zero] at h₀
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h₀
  filter_upwards [hc,hg,rate_pos hf,hf.eventually (near_data n s),hf.eventually (near_cross hn hs h)]
    with j hj hgj hd hj' hx
  rw [Function.comp_apply,actual_cap_eq hn hs hj'.1 hgj hx.2.2,abs_div,abs_of_pos hd,
    div_le_iff₀ hd,mul_assoc,← sq]
  exact hj

end Planar.BAH