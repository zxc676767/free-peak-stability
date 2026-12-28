import ODParams
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension JS JGTV ND Ref BP
variable {n : ℕ} {s u v y c : ℝ} {f : Space n → ℝ}
  {F : ℕ → Space n → ℝ} {U : ℕ → Set (Space n)} {a : ℝ}

open BP V.Free
def clockAt (s u v : ℝ) (f : Space n → ℝ) := BP.time (-s) (offsetF s u v f)

def amount (s u v : ℝ) (f : Space n → ℝ) (d : ℝ) :=
  (slopeF s u v f)^n * Real.exp ((1+(n:ℝ)*s)*d) * BP.moment n (T s) 0

theorem exp_split (n : ℕ) (s d : ℝ) :
    Real.exp ((1+(n:ℝ)*s)*d)=Real.exp d * Real.exp (s*d)^n := by
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

theorem zero_lost (n : ℕ) (s : ℝ) : lost n s 0=0 := by
  simp [lost,V.Flat.small,BP.time]

theorem amount_eq (hs : 0<1+(n:ℝ)*s) (hc : 0≤offsetF s u v f)
    (hc' : -s*offsetF s u v f<1) :
    JS.mass s u v f = (1-lost n s (offsetF s u v f)) *
      amount s u v f (clockAt s u v f) := by
  unfold amount clockAt JS.mass JS.secant JS.model
  rw [moment_scale,exp_split]
  rcases hc.eq_or_lt with hh|hh
  · rw [← hh,zero_lost,V.high_zero]
    simp [BP.time]
  have h₁ := MT.time_pos (show offsetF s u v f∈BP.interval (-s) from ⟨hh,hc'⟩)
  have h₂ := V.Free.mass_scale hs h₁
  rw [T_time (show offsetF s u v f∈BP.interval (-s) from ⟨hh,hc'⟩)] at h₂
  rw [← h₂]
  unfold V.Flat.retain lost
  ring

theorem lost_bound (n : ℕ) (s : ℝ) :
    ∃ C>0, ∀ᶠ c in 𝓝 (0:ℝ), 0≤c → |lost n s c|≤C*c^(n+1) := by
  let m := (1 / moment n (T s) 0) / ((n:ℝ)+1)
  obtain ⟨b,hb,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((lost_limit n s).abs.eventually_lt_const (lt_add_one |m|))
  refine ⟨|m|+1,by positivity,?_⟩
  filter_upwards [eventually_lt_nhds hb] with c hc
  intro hc'
  rcases hc'.eq_or_lt with rfl|hp
  · simp [zero_lost]
  have ht : |lost n s c/c^(n+1)| < |m|+1 := hh (show c∈Ioo 0 b from ⟨hp,hc⟩)
  rw [abs_div,abs_of_pos (pow_pos hp (n+1))] at ht
  exact ((div_lt_iff₀ (pow_pos hp (n+1))).mp ht).le

theorem amount_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s)) :
    Tendsto (fun j => (amount s u v (F j) (clockAt s u v (F j))-1)/Real.sqrt (V.errorV s (F j)))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := lost_bound n s
  obtain ⟨A,hA,hD⟩ := near_bound hn hs h
  have hh := (offset_limit hn hs h).comp hf
  have h₁ := ((error_limit n s).comp hf).sqrt
  rw [Real.sqrt_zero] at h₁
  have h₂ := hh.const_mul (-s)
  rw [mul_zero] at h₂
  let D := 4/V.coeff n s
  have h₃ := ((error_limit n s).comp hf).const_mul (C*D)
  rw [mul_zero] at h₃
  have h₄ := h₁.const_mul (2*(A+C*D))
  rw [mul_zero] at h₄
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₄
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hf.eventually hD,hf.eventually (near_data n s),
    hf.eventually (near_cross hn hs h),hh.eventually hB,
    h₂.eventually_lt_const zero_lt_one,h₃.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
    with j hj hi hc hb hx hv
  let r := V.Free.lost n s (offsetF s u v (F j))
  let e := V.errorV s (F j)
  have he : 0<e := hi.2
  have hr : |r|≤C*D*e := by
    rw [mul_assoc]
    exact (hb hc.2.1).trans (mul_le_mul_of_nonneg_left hj.2.2.2 hC.le)
  have h₅ : 1/2≤1-r := by
    have h₆ : |r|<1/2 := hr.trans_lt hv
    linarith only [(abs_lt.mp h₆).2]
  let a := amount s u v (F j) (clockAt s u v (F j))
  have ht : |(1-r)*(a-1)| ≤ (A+C*D)*e := by
    rw [show (1-r)*(a-1)=JS.mass s u v (F j)-1+r by
      rw [amount_eq hs hc.2.1 hx];change _=(1-r)*a-1+r;ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add hj.2.2.1 hr)
  rw [abs_mul,abs_of_pos (by linarith only [h₅] : 0<1-r)] at ht
  change |(a-1)/Real.sqrt e|≤2*(A+C*D)*Real.sqrt e
  rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr he),div_le_iff₀ (Real.sqrt_pos.mpr he),
    mul_assoc (2*(A+C*D)),← sq,Real.sq_sqrt he.le]
  linarith only [ht,mul_le_mul_of_nonneg_right h₅ (abs_nonneg (a-1))]

end Planar.BAQ
