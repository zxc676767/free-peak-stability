import FLZero

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

def trade (n : ℕ) (s : ℝ) :=
  ((1/moment n (T s) 0) / ((n:ℝ)+1)) / peak n s ^ (n+1)

theorem trade_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : 0 < trade n s := by
  have hp := peak_pos hn hs
  have hm := mass_pos (T_arc s) hs
  unfold trade
  positivity

theorem sharp_lower (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a < trade n s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ f : Space n → ℝ, Law s f → ε ≤ TD.dist s f →
      a * ε^(n+1) ≤ FP.dist s f := by
  have hp := peak_pos hn hs
  let r := fun ε : ℝ => (1-a*ε^n)/peak n s
  let d := fun ε : ℝ => ε*r ε
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto r (𝓝[>] (0:ℝ)) (𝓝 (1/peak n s)) := by
    simpa only [zero_pow hn.ne',mul_zero,sub_zero] using
      ((((ht.pow n).const_mul a).const_sub 1).div_const (peak n s))
  have hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [zero_mul] using ht.mul hr,?_⟩
    filter_upwards [self_mem_nhdsWithin,hr.eventually (eventually_gt_nhds
      (one_div_pos.mpr hp))] with ε h h'
    exact mul_pos h h'
  have hc := ((Flat.small_limit n s 0).comp hd).mul (hr.pow (n+1))
  rw [pow_zero,div_pow,one_pow,← div_eq_mul_one_div] at hc
  have hlim : Tendsto (fun ε => Flat.small n s 0 (d ε) / ε^(n+1)) (𝓝[>] (0:ℝ))
      (𝓝 (trade n s)) := by
    apply hc.congr'
    filter_upwards [self_mem_nhdsWithin,hr.eventually (eventually_gt_nhds
      (one_div_pos.mpr hp))] with ε h h'
    simp only [Function.comp_apply,d,mul_pow]
    rw [← div_div,div_mul_cancel₀ _ (pow_pos h' _).ne']
  filter_upwards [self_mem_nhdsWithin,hd.eventually self_mem_nhdsWithin,
    hlim.eventually (eventually_gt_nhds ha)] with ε he he' he''
  intro f hf hh
  refine le_trans (le_min ((lt_div_iff₀ (pow_pos he _)).mp he'').le ?_)
    (free_lower hf hn hs (show 0 < d ε from he'))
  have h₀ : peak n s * d ε = ε - a*ε^(n+1) := by
    unfold d r
    field_simp
    ring
  linarith only [h₀,hh]

end Planar.FL

