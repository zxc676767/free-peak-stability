import Z9GKernel
import Z9GCdf
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z9G
set_option maxHeartbeats 1200000
variable {n m : ℕ} {x y a p q u : ℝ}


theorem shift_pos (hn : 0 < n) : 0 < (n:ℝ)-1/3 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem F_anti (hn : 0 < n) : JH.F (n+1) (n+1) ≤ JH.F n n := by
  rw [succ_cdf _ (by positivity),recurrence hn (by positivity)]
  exact div_le_div_of_nonneg_right (by linarith only [mode_step hn]) (by positivity)

theorem F_mono (hn : 0 < n) : JH.F n (n-1/3) ≤ JH.F (n+1) ((n:ℝ)+1-1/3) := by
  rw [recurrence hn (shift_pos hn),add_sub_right_comm,succ_cdf _ (by linarith [shift_pos hn])]
  exact div_le_div_of_nonneg_right (by linarith only [shift_step hn rfl]) (by positivity)

theorem F_upper (hn : 0 < n) : 1/2 ≤ JH.F n n := by
  apply le_of_tendsto JH.F_center
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [Nat.cast_succ]
    exact (F_anti (hn.trans_le hm)).trans ih

theorem F_lower (hn : 0 < n) : JH.F n (n-1/3) ≤ 1/2 := by
  apply ge_of_tendsto JH.F_center
  filter_upwards [eventually_ge_atTop n] with m hm
  have he : JH.F n (n-1/3) ≤ JH.F m (m-1/3) := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      rw [Nat.cast_succ]
      exact ih.trans (F_mono (hn.trans_le hm))
  apply he.trans
  rw [← cdf_eq (hn.trans_le hm),← cdf_eq (hn.trans_le hm)]
  exact monotone_cdf _ (sub_le_self _ (by norm_num))

theorem bracket (hn : 0 < n) :
    cdf (JA.law n) (n-1/3) ≤ 1/2 ∧ 1/2 ≤ cdf (JA.law n) n := by
  rw [cdf_eq hn,cdf_eq hn]
  exact ⟨F_lower hn,F_upper hn⟩

end Planar.Z9G