import QBLengths

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r k j t : ℕ}


theorem N_ratio : Tendsto
    (fun j => (↑(∑ i ∈ Finset.range j, N i):ℝ)/N j) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hh := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp N_tendsto).const_div_atTop 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · exact Eventually.of_forall (fun j => by positivity)
  filter_upwards with j
  change (↑(∑ i ∈ Finset.range (j+1), N i):ℝ)/N (j+1) ≤ (2:ℝ)/N j
  rw [Finset.sum_range_succ,N_succ,Nat.cast_add,Nat.cast_pow,sq,← div_div]
  have hn : (0:ℝ) < N j := by exact_mod_cast N_pos j
  apply div_le_div_of_nonneg_right _ hn.le
  rw [div_le_iff₀ hn]
  have he : (↑(∑ i ∈ Finset.range j, N i):ℝ) ≤ N j := by exact_mod_cast sum_N_le j
  linarith only [he]

theorem B_ratio (hr : 0 < r) : Tendsto
    (fun j => (B r j:ℝ)/(r*N j)) atTop (𝓝 0) := by
  apply N_ratio.congr'
  filter_upwards with j
  rw [B,Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (r:ℝ) ≠ 0)]

theorem B_small (hr : 0 < r) : Tendsto
    (fun j => (B r j:ℝ)/B r (j+1)) atTop (𝓝 0) := by
  have hb := B_ratio hr
  have ht := hb.div (hb.add_const 1) (by norm_num)
  norm_num at ht
  apply ht.congr'
  filter_upwards with j
  have hn := N_pos j
  rw [B_succ,Nat.cast_add,Nat.cast_mul]
  field_simp

theorem B_main (hr : 0 < r) : Tendsto
    (fun j => (r:ℝ)*N j/B r (j+1)) atTop (𝓝 1) := by
  have ht := (B_small hr).const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with j
  have hn := N_pos j
  rw [B_succ,Nat.cast_add,Nat.cast_mul]
  field_simp

end Planar.QB
