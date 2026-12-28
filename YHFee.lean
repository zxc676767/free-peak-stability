import YHFeeBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YH
open Ref XT
variable {n : ℕ} {s c d y z : ℝ}

variable {r : ℝ}

/-- Equality for one sign test determines the intercept, even when the
coefficient of the clock is zero. Compare the optimal fee at a second
quantile, then send the second parameter to the first from either side. -/
theorem fee_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hr : 0≤r) (h : ℝ) :
    fee n s r h = r * price n s c - c*h ↔ h=r*(a n s c-q n s) := by
  constructor
  · intro he
    have h₀ (d : ℝ) (hd : d∈Ioo (-1:ℝ) 1) :
        (c-d)*h≤(c-d)*(r*(a n s d-q n s)) := by
      have hl := (fee_le hn hs hd hr h).trans_eq he
      have hu := (fee_le hn hs hc hr _).trans_eq (fee_at hn hs hd hr)
      linarith only [hl,hu]
    have ht : ContinuousAt (fun d => r*(a n s d-q n s)) c :=
      continuousAt_const.mul ((a_contAt hs hc).sub continuousAt_const)
    apply le_antisymm
    · refine ge_of_tendsto ((ht.tendsto).mono_left (nhdsWithin_le_nhds (s:=Iio c))) ?_
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (isOpen_Ioo.mem_nhds hc)] with d hd hd'
      exact le_of_mul_le_mul_left (h₀ d hd') (sub_pos.mpr hd)
    refine le_of_tendsto ((ht.tendsto).mono_left (nhdsWithin_le_nhds (s:=Ioi c))) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioo.mem_nhds hc)] with d hd hd'
    exact le_of_mul_le_mul_left (by linarith only [h₀ d hd']) (sub_pos.mpr (show c<d from hd))
  rintro rfl
  exact fee_at hn hs hc hr

theorem price_support (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) :
    price n s d ≤ price n s c + (d-c)*(a n s c-q n s) := by
  have h := (fee_le hn hs hd zero_le_one _).trans_eq (fee_at hn hs hc zero_le_one)
  linarith only [h]

theorem price_support_lt (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (hne : c≠d) :
    price n s d < price n s c + (d-c)*(a n s c-q n s) := by
  refine (price_support hn hs hc hd).lt_of_ne fun he => ?_
  have he' := (fee_eq hn hs hd zero_le_one (1*(a n s c-q n s))).mp
    (by rw [fee_at hn hs hc zero_le_one];linarith only [he])
  exact hne ((a_strict hs).injOn hc hd (by linarith only [he']))

end Planar.YH
