import VFShift

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Flat
open BP Ref
variable {n k : ℕ} {s c m x y d ε a b : ℝ}

theorem integral_first (hs : 0 < 1+(n:ℝ)*s) (hc : 0 ≤ c) (d : ℝ) :
    (∫ x in Ioi (0:ℝ), flat n s c x * (d+x)^1) = avg n (high s c)+1+d := by
  obtain ⟨hi,hj,_,hm,he,_⟩ := density_stats hs hc
  simp_rw [pow_one,mul_add]
  rw [integral_add (hi.integrable.mul_const d) hj.integrable,integral_mul_const,hm,he]
  ring

theorem integral_second (hs : 0 < 1+(n:ℝ)*s) (hc : 0 ≤ c) (d : ℝ) :
    (∫ x in Ioi (0:ℝ), flat n s c x * (d+x)^2) =
      BP.var n (high s c)+1+(avg n (high s c)+1+d)^2 := by
  obtain ⟨hi,hj,hk,hm,he,hf⟩ := density_stats hs hc
  have ha (x : ℝ) : flat n s c x * (d+x)^2 =
      d^2 * flat n s c x + 2*d*(flat n s c x*x) + flat n s c x*x^2 := by ring
  simp_rw [ha]
  rw [integral_add (show Integrable (fun x => d^2 * flat n s c x + 2*d*(flat n s c x*x))
      (volume.restrict (Ioi 0)) from (hi.integrable.const_mul (d^2)).add (hj.integrable.const_mul (2*d))) hk.integrable,
    integral_add (hi.integrable.const_mul (d^2)) (hj.integrable.const_mul (2*d)),
    integral_const_mul,integral_const_mul,hm,he,hf]
  ring

def bias (n : ℕ) (s d : ℝ) := d-loss n s (T (-s) d)

theorem bias_eq (hs : 0 < 1+(n:ℝ)*s) (hd : 0 < d) :
    retain n s d * bias n s d = (Center.mu n s+1)*small n s 0 d-small n s 1 d := by
  have h := shifted_raw hs hd (by decide : 1 ≤ 2)
  rw [integral_first hs (T_pos (-s) hd).le] at h
  simp only [pow_one] at h
  rw [(ref_stats hs).2.2.1] at h
  unfold retain at h ⊢
  unfold bias loss
  linarith only [h]

theorem gap_eq (hs : 0 < 1+(n:ℝ)*s) (hd : 0 < d) :
    gap n s (T (-s) d) =
      (small n s 2 d - (sigma2 n s+1+(Center.mu n s+1)^2)*small n s 0 d)/retain n s d +
        bias n s d * (2*(Center.mu n s+1) + bias n s d) := by
  have h := shifted_raw hs hd le_rfl
  rw [integral_second hs (T_pos (-s) hd).le,(ref_stats hs).2.2.2] at h
  rw [← sub_eq_iff_eq_add,eq_div_iff (ratio_density hs hd).1.ne']
  unfold retain at h ⊢
  unfold gap bias loss
  linarith only [h]

theorem small0 (n : ℕ) (s : ℝ) :
    Tendsto (small n s 0) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (small_limit n s 0).mul (ht.pow (n+1))
  rw [zero_pow (by omega : n+1 ≠ 0),mul_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact div_mul_cancel₀ _ (pow_pos hd _).ne'

theorem retain_limit (n : ℕ) (s : ℝ) :
    Tendsto (retain n s) (𝓝[>] 0) (𝓝 1) := by
  simpa only [retain,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub (small0 n s)

end Planar.V.Flat
