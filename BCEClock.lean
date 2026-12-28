import YHResult

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.BCE
open Ref XT YH
variable {n : ℕ} {s : ℝ}

theorem inside_left : ∀ᶠ c in 𝓝[>] (-1:ℝ), c ∈ Ioo (-1:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (-1:ℝ)<1))] with c hc hd
  exact ⟨hc,hd⟩

theorem inside_right : ∀ᶠ c in 𝓝[<] (1:ℝ), c ∈ Ioo (-1:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (-1:ℝ)<1))] with c hc hd
  exact ⟨hd,hc⟩

theorem mass_limit (hs : 0<1+(n:ℝ)*s) :
    Tendsto (massTo n s) atTop (𝓝 (FG.J n s 0)) := by
  have hl := intervalIntegral_tendsto_integral_Ioi 0 (w_int hs) tendsto_id
  rw [mass] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact intervalIntegral.integral_of_le ht

theorem mass_lt (hs : 0<1+(n:ℝ)*s) {t : ℝ} (ht : 0≤t) :
    massTo n s t < FG.J n s 0 := by
  have ha : t<t+1 := by linarith
  refine ((massTo_strict n s) ht (ht.trans ha.le) ha).trans_le ?_
  apply ge_of_tendsto (mass_limit hs)
  filter_upwards [eventually_ge_atTop (t+1)] with u hu
  exact (massTo_strict n s).monotoneOn (ht.trans ha.le) ((ht.trans ha.le).trans hu) hu

/-- The height quantile tends to zero or infinity at the two open ends. -/
theorem clock_limits (hs : 0<1+(n:ℝ)*s) :
    Tendsto (b n s) (𝓝[>] (-1:ℝ)) (𝓝 0) ∧
    Tendsto (b n s) (𝓝[<] (1:ℝ)) atTop := by
  have hv : Continuous (fun c : ℝ => (1+c)*FG.J n s 0/2) := by fun_prop
  constructor
  · have hv₀ : Tendsto (fun c : ℝ => (1+c)*FG.J n s 0/2) (𝓝[>] (-1:ℝ)) (𝓝 0) := by
      simpa using (hv.tendsto (-1)).mono_left (nhdsWithin_le_nhds (s:=Ioi (-1:ℝ)))
    apply tendsto_order.mpr
    constructor
    · intro t ht
      exact inside_left.mono fun _ hc => ht.trans (b_pos hs hc)
    intro t ht
    have hp : 0<massTo n s t := by
      have h := massTo_strict n s (left_mem_Ici (a:=(0:ℝ))) ht.le ht
      simpa [massTo] using h
    filter_upwards [inside_left,hv₀.eventually_lt_const hp] with c hc h
    exact ((massTo_strict n s).lt_iff_lt (b_pos hs hc).le ht.le).mp
      ((show massTo n s (b n s c) = _ from b_mass hs hc).trans_lt h)
  · have hv₁ : Tendsto (fun c : ℝ => (1+c)*FG.J n s 0/2) (𝓝[<] (1:ℝ))
        (𝓝 (FG.J n s 0)) := by
      convert (hv.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))) using 2
      ring
    apply tendsto_atTop.mpr
    intro t
    have ht : 0 ≤ max t 0 := le_max_right _ _
    filter_upwards [inside_right,hv₁.eventually_const_lt (mass_lt hs ht)] with c hc h
    exact (le_max_left _ _).trans (((massTo_strict n s).lt_iff_lt ht (b_pos hs hc).le).mp
      (h.trans_eq (show massTo n s (b n s c) = _ from b_mass hs hc).symm)).le

theorem weight_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    Tendsto (w n s) atTop (𝓝 0) := by
  have hl := ((mass_limit (smaller hs (Nat.sub_le n 1))).const_mul (n:ℝ)).sub
    ((mass_limit hs).const_mul (1+(n:ℝ)*s))
  rw [w_step hn hs,sub_self] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact w_primitive hn s ht

theorem price_limits (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    Tendsto (price n s) (𝓝[>] (-1:ℝ)) (𝓝 0) ∧
    Tendsto (price n s) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have aux (L : Filter ℝ) (hi : ∀ᶠ c in L, c ∈ Ioo (-1:ℝ) 1)
      (hw : Tendsto (fun c => w n s (b n s c)) L (𝓝 0)) :
      Tendsto (price n s) L (𝓝 0) := by
    have h := ((hw.const_mul 2).div_const (n:ℝ)).div_const (FG.J n s 0)
    rw [mul_zero,zero_div,zero_div] at h
    exact h.congr' (hi.mono fun _ hc => (price_formula hn hs hc).symm)
  have h₀ : Tendsto (w n s) (𝓝 0) (𝓝 0) := by
    simpa only [show w n s 0=0 by simp [w,T_zero,zero_pow hn.ne']] using (w_cont n s).tendsto 0
  exact ⟨aux _ inside_left (h₀.comp (clock_limits hs).1),
    aux _ inside_right ((weight_limit hn hs).comp (clock_limits hs).2)⟩

end Planar.BCE
