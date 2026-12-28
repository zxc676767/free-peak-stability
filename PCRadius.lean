import PCGauge
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

theorem radius_limit (hn : 0<n) (hk : PR.Solid K) (hd : PR.Solid D) (ht : 0<t) :
    Tendsto (fun τ : ℝ => volRadius (t • K+τ • D)) (𝓝[>] 0) (𝓝 (t*volRadius K)) := by
  obtain ⟨P,_,hP,he⟩ := OU.positive_polynomial hk hd
  have hh : Tendsto (fun τ : ℝ => τ/t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using
      (show Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).div_const t
  have hu := ((P.continuous.tendsto 0).comp hh).const_mul (t^n)
  rw [←Polynomial.coeff_zero_eq_eval_zero,hP] at hu
  have hv := hk.pos
  have hw := hu.rpow_const (p:=1/(n:ℝ)) (Or.inl (by positivity))
  rw [Real.mul_rpow (pow_nonneg ht.le _) hv.le,one_div,
    Real.pow_rpow_inv_natCast ht.le hn.ne'] at hw
  unfold volRadius
  simp only [one_div]
  refine hw.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ' : 0<τ := hτ
  have hp := div_pos hτ' ht
  dsimp only [Function.comp_apply]
  rw [OU.mixed_volume hk hd ht hτ',←OU.positive_volume hk hd hp,←he _ hp.le]

theorem radius_mono (hk : PR.Solid K) (hd : PR.Solid D) (hz : 0∈K)
    (ha : 0≤a) (hab : a≤b) (hτ : 0<τ) :
    volRadius (a • K+τ • D) ≤ volRadius (b • K+τ • D) := by
  exact Real.rpow_le_rpow measureReal_nonneg
    (measureReal_mono (OU.layer_nested hk hz hd ha hab hτ)
      (ON.solid_mix hk hd b hτ).compact.measure_lt_top.ne) (by positivity)

theorem uniform_radii (hn : 0<n) (hk : PR.Solid K) (hd : PR.Solid D) (hz : 0∈K)
    (s : ℝ) :
    ∃ l>0, ∃ R>0, ∃ c>0, ∀ᶠ τ in 𝓝[>] (0:ℝ),
      let r := fun y => volRadius (T s y • K+τ • D)
      (∀ y∈Ioo (1:ℝ) 4, l≤r y ∧ r y≤R) ∧
      ∀ a∈Ioo (1:ℝ) 2, ∀ b∈Ioo (3:ℝ) 4, c≤1/r a-1/r b := by
  have h₁ := T_pos s zero_lt_one
  have h₂ := T_pos s (by norm_num : (0:ℝ)<2)
  have h₃ := T_pos s (by norm_num : (0:ℝ)<3)
  have h₄ := T_pos s (by norm_num : (0:ℝ)<4)
  have hv := vol_pos hk
  have hp := mul_pos h₁ hv
  have hq := mul_pos h₄ hv
  have hx := mul_pos h₂ hv
  have hy := mul_pos h₃ hv
  have hg := sub_pos.mpr (one_div_lt_one_div_of_lt hx
    (mul_lt_mul_of_pos_right (T_strict s (by norm_num : (2:ℝ)<3)) hv))
  have hh := ((tendsto_const_nhds (x:=(1:ℝ))).div (radius_limit hn hk hd h₂) hx.ne').sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div (radius_limit hn hk hd h₃) hy.ne')
  refine ⟨_,half_pos hp,_,add_pos hq zero_lt_one,_,half_pos hg,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (radius_limit hn hk hd h₁).eventually_const_lt (half_lt_self hp),
    (radius_limit hn hk hd h₄).eventually_lt_const (lt_add_of_pos_right _ zero_lt_one),
    hh.eventually_const_lt (half_lt_self hg)] with τ hτ ha hb hc
  have hτ' : 0<τ := hτ
  constructor
  · intro y hy'
    have ht := T_pos s (zero_lt_one.trans hy'.1)
    exact ⟨ha.le.trans (radius_mono hk hd hz h₁.le ((T_strict s hy'.1).le) hτ'),
      (radius_mono hk hd hz ht.le ((T_strict s hy'.2).le) hτ').trans hb.le⟩
  intro a ha' b hb'
  have ht := T_pos s (zero_lt_one.trans ha'.1)
  exact hc.le.trans (sub_le_sub
    (one_div_le_one_div_of_le (vol_pos (ON.solid_mix hk hd _ hτ'))
      (radius_mono hk hd hz ht.le (T_strict s ha'.2).le hτ'))
    (one_div_le_one_div_of_le (vol_pos (ON.solid_mix hk hd _ hτ'))
      (radius_mono hk hd hz h₃.le (T_strict s hb'.1).le hτ')))

end Planar.PC