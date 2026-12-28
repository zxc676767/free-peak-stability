import VSharp

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


/-- Even a non-power modulus which is little-o of the sharp scale fails
at every sufficiently small positive deficit, with the peak fixed. -/
theorem no_little_o (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    {g : ℝ → ℝ} (hg : Tendsto (fun t => g t / root n t) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f : Space n → ℝ, Law s f ∧ M f = m ∧
      errorV s f = ε ∧ g ε < TD.dist s f := by
  obtain ⟨b,hb,hb'⟩ := exists_between (constant_pos hn hs)
  filter_upwards [self_mem_nhdsWithin,hg.eventually (gt_mem_nhds hb),
    sharp_witness hn hs hm hb'] with t ht h₁ h₂
  obtain ⟨f,hf,hM,he,hl⟩ := h₂
  exact ⟨f,hf,hM,he,(div_lt_div_iff_of_pos_right (root_pos n ht)).mp (h₁.trans hl)⟩

theorem optimal_power (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    {p : ℝ} (hp : 1/((n:ℝ)+1) < p) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f : Space n → ℝ, Law s f ∧ M f = m ∧
      errorV s f = ε ∧ C * ε^p < TD.dist s f := by
  apply no_little_o hn hs hm (g:=fun t => C * t^p)
  have ht := ((Real.continuousAt_rpow_const 0 _ (Or.inr (sub_pos.mpr hp).le)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).const_mul C
  rw [Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_sub (show 0 < t from ht),root,mul_div_assoc]

end Planar.V
