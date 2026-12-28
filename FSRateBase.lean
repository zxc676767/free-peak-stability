import FSRef

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

theorem times_small {u v : ℕ → ℝ} {b : ℝ}
    (hu : ∀ᶠ i in atTop, |u i| ≤ b) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun i => u i * v i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := hv.abs.const_mul b
  rw [abs_zero,mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun i => abs_nonneg _) ?_
  filter_upwards [hu] with i hi
  rw [Function.comp_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)

def rate (s c : ℝ) := if c = 0 then (1+s)/2 else V.Free.lost 1 s c / c^2

theorem rate_eq (s c : ℝ) : V.Free.lost 1 s c = rate s c * c^2 := by
  rw [rate]
  split_ifs with h
  · subst c
    simp [V.Free.lost,V.Flat.small,BP.time]
  exact (div_mul_cancel₀ _ (pow_ne_zero 2 h)).symm

theorem rate_zero (hs : 0 < 1+s) {c : ℕ → ℝ} (ht : Tendsto c atTop (𝓝 0))
    (hn : ∀ᶠ i in atTop, 0 ≤ c i) : Tendsto (fun i => rate s (c i)) atTop (𝓝 ((1+s)/2)) := by
  have hh := V.Free.lost_limit 1 s
  rw [ref0 hs,one_div,one_div,inv_inv,Nat.cast_one,show (1:ℝ)+1 = 2 by norm_num] at hh
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh hU)
  filter_upwards [hn,ht.eventually (eventually_lt_nhds hb)] with i hi hi'
  change rate s (c i) ∈ U
  rcases hi.eq_or_lt with he|he
  · rw [rate,if_pos he.symm]
    exact mem_of_mem_nhds hU
  rw [rate,if_neg he.ne']
  exact hb' (show c i ∈ Ioo 0 b from ⟨he,hi'⟩)

end Planar.FS
