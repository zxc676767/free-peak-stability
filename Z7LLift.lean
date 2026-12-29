import Z7LCDF
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z7
open JA
set_option maxHeartbeats 900000

open ND Dimension Center CX
variable {n : ℕ} {f : Space n → ℝ}

theorem lifted_linear (hn : 0 < n) (hf : Law 0 f) (t : ℝ) :
    |cdf (lifted (sampling f) (information f)) (t+(BL.mean f+1)) -
      QC.Phi (t / Real.sqrt ((n:ℝ)+1))| ≤
    3*(L/Real.sqrt ((n:ℝ)+1)) + ((n:ℝ)-BL.variance f)/(n+1) := by
  letI := hf.sampling_prob
  have hs : 0 < 1+(n:ℝ)*0 := by simp
  obtain ⟨F,c,h⟩ := hf.matching hn hs
  obtain ⟨hi,hi2,_⟩ := hf.moments hn hs
  have hX := momentsQ (W_measurable n 0) (Ref.W_integrable hs) (Ref.W_second_integrable hs)
  have hY := momentsQ (info_meas hf) hi hi2
  have hm := contract h
  dsimp only at hX hY
  rw [Ref.W_mean hs,Ref.W_variance hs,BL.sigma_log,BL.mu_log,gamma_lift hn,
    ←Nat.cast_succ] at hX
  rw [gamma_lift hn,← Nat.cast_succ] at hm
  have hp := paired hX.1 hY.1 hX.2.1 hY.2.1 hX.2.2.1 hY.2.2.1 hm
  have hle : BL.variance f ≤ (n:ℝ) := (QS.raw hn hf (by norm_num : (0:ℝ) < 1) 0).1
  have hv := bound_cdf (Nat.succ_pos n) hp (by
    rw [hY.2.2.2,hX.2.2.2,Nat.cast_succ]
    exact add_le_add_right hle 1) t
  rw [hY.2.2.2,hX.2.2.2,Nat.cast_succ,add_sub_add_right_eq_sub] at hv
  exact hv

def universal : ℝ := 10 * (3 * L + 1 + 1/TG.K) + (2+2/TG.K)

theorem universal_pos : 0 < universal := by
  have := TG.K_pos
  have := Lpos
  unfold universal
  positivity


theorem scale_num {m v : ℝ} (hm : 0 < m) (_hv : 0 ≤ v) (hle : v ≤ m) :
    10*(3*(L/Real.sqrt (m+1)) + (m-v)/(m+1) + 1/Real.sqrt (m+1)/TG.K) +
      (2+2/TG.K)*(1-v/(m+1)) ≤ universal*(1/Real.sqrt m+(1-v/m)) := by
  let d := 1-v/m
  let r := 1/Real.sqrt m+d
  have hs : 0 < Real.sqrt m := by positivity
  have hd : 0 ≤ d := sub_nonneg.mpr ((div_le_one hm).mpr hle)
  have he : 1/Real.sqrt m ≤ r := le_add_of_nonneg_right hd
  have h1 : 1/Real.sqrt (m+1) ≤ r :=
    (div_le_div_of_nonneg_left zero_le_one hs (Real.sqrt_le_sqrt (by linarith))).trans he
  have h2 : (m-v)/(m+1) ≤ d := by
    have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hm (show m ≤ m+1 by linarith)
    exact h.trans_eq (by unfold d;field_simp)
  have h3 : (m-v)/(m+1) ≤ r := h2.trans (le_add_of_nonneg_left (by positivity))
  have h4 : 1-v/(m+1) ≤ r := by
    rw [show 1-v/(m+1) = 1/(m+1)+(m-v)/(m+1) by field_simp;ring]
    exact add_le_add (div_le_div_of_nonneg_left zero_le_one hs (root_le hm)) h2
  have h5 := mul_le_mul_of_nonneg_left h1 Lpos.le
  have h6 := div_le_div_of_nonneg_right h1 TG.K_pos.le
  have h7 := mul_le_mul_of_nonneg_left h4 (by have := TG.K_pos;positivity : 0 ≤ 2+2/TG.K)
  change _ ≤ universal*r
  unfold universal
  have H := add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℝ) ≤ 3)) h3) h6)
    (by norm_num : (0:ℝ) ≤ 10)) h7
  convert H using 1 <;> ring

end Planar.Z7
