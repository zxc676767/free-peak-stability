import BCTResult

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCJ
open BCT BCL YH ICZ
variable {n : ℕ} {s c d : ℝ}
variable {ι : Type*} [Fintype ι] {m : ι → ℝ}

/-- Continuity of a selection of supporting slopes forces differentiability.
The two endpoint slopes bound the secant on either side of the point. -/
theorem from_support {f g : ℝ → ℝ} (hc : c∈Ioo (-1:ℝ) 1) (hg : ContinuousAt g c)
    (hf : ∀ x∈Ioo (-1:ℝ) 1, ∀ y∈Ioo (-1:ℝ) 1, f y≤f x+(y-x)*g x) :
    HasDerivAt f (g c) c := by
  have hh : ∀ᶠ y in 𝓝[≠] c,
      min (g y) (g c) ≤ _root_.slope f c y ∧ _root_.slope f c y ≤ max (g y) (g c) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioo.mem_nhds hc)] with y hy hy'
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show y≠c from hy) with h|h
    · have ht := sub_neg.mpr h
      exact ⟨min_le_of_right_le ((le_div_iff_of_neg ht).mpr (by linarith only [hf c hc y hy'])),
        le_max_of_le_left ((div_le_iff_of_neg ht).mpr (by linarith only [hf y hy' c hc]))⟩
    have ht := sub_pos.mpr h
    exact ⟨min_le_of_left_le ((le_div_iff₀ ht).mpr (by linarith only [hf y hy' c hc])),
      le_max_of_le_right ((div_le_iff₀ ht).mpr (by linarith only [hf c hc y hy']))⟩
  have lo : Tendsto (fun y => min (g y) (g c)) (𝓝[≠] c) (𝓝 (g c)) := by
    simpa only [min_self] using ((hg.min (continuousAt_const (y:=g c))).mono_left
      (nhdsWithin_le_nhds (s:={c}ᶜ)))
  have hi : Tendsto (fun y => max (g y) (g c)) (𝓝[≠] c) (𝓝 (g c)) := by
    simpa only [max_self] using ((hg.max (continuousAt_const (y:=g c))).mono_left
      (nhdsWithin_le_nhds (s:={c}ᶜ)))
  exact hasDerivAt_iff_tendsto_slope.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2))

end Planar.BCJ
