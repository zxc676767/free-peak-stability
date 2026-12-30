import Z8JData
import Z8GLeaves
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Real Set
namespace Planar.Z8J
set_option maxHeartbeats 1600000
variable {x p P k K u U T B F v R d : ℚ} {w : Data} {e : ℕ} {phi : ℚ → ℚ → Bool}


theorem partialLog_le (hx : 0 ≤ x) (hx' : x < 1) :
    (partialLog x : ℝ) ≤ log (1+(x:ℝ)) - log (1-(x:ℝ)) := by
  have h : 0 ≤ (x:ℝ) := by exact_mod_cast hx
  have hh : |(x:ℝ)| < 1 := by rw [abs_of_nonneg h]; exact_mod_cast hx'
  refine le_trans ?_ (sum_le_hasSum (Finset.range 8) (fun i _ => by positivity)
    (Real.hasSum_log_sub_log_of_abs_lt_one hh))
  apply le_of_eq
  unfold partialLog
  norm_num [Finset.sum_range_succ]
  ring

theorem two_bound : (partialLog (1/3) : ℝ) ≤ log 2 := by
  apply (partialLog_le (by norm_num) (by norm_num : (1:ℚ)/3 < 1)).trans_eq
  rw [←Real.log_div (by norm_num) (by norm_num)]
  norm_num

theorem small_bound {a : ℚ} (ha : 0 < a) (ha' : a ≤ 1) :
    (partialLog ((1-a)/(1+a)) : ℝ) ≤ -log (a:ℝ) := by
  have h₁ := div_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 1+a by positivity)
  have h₂ : (1-a)/(1+a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h : 0 < (a:ℝ) := by exact_mod_cast ha
  apply (partialLog_le h₁ h₂).trans_eq
  have h₃ : 1+(((1-a)/(1+a):ℚ):ℝ) = 2/(1+(a:ℝ)) := by
    push_cast;field_simp;ring
  have h₄ : 1-(((1-a)/(1+a):ℚ):ℝ) = 2*(a:ℝ)/(1+(a:ℝ)) := by
    push_cast;field_simp;ring
  rw [h₃,h₄,←Real.log_div (by positivity) (by positivity),
    show (2/(1+(a:ℝ)))/(2*(a:ℝ)/(1+(a:ℝ))) = (a:ℝ)⁻¹ by field_simp,Real.log_inv]

theorem logOK_sound (h : logOK p T e = true) : (T:ℝ) ≤ -log (1-(p:ℝ)) := by
  unfold logOK at h
  simp only [decide_eq_true_eq] at h
  let a := (1-p)*2^e
  obtain ⟨ha,ha',ht⟩ := h
  have hp : (0:ℝ) < 1-(p:ℝ) := by
    exact_mod_cast (pos_of_mul_pos_left ha (by positivity))
  rcases ht with ht|ht
  · have hT : (T:ℝ) ≤ (p:ℝ) := by exact_mod_cast ht
    linarith only [hT,Real.log_le_sub_one_of_pos hp]
  have h₁ : (T:ℝ) ≤ (e:ℝ)*(partialLog (1/3):ℝ) + (partialLog ((1-a)/(1+a)) : ℝ) := by
    unfold a
    exact_mod_cast ht
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left two_bound (Nat.cast_nonneg (α:=ℝ) e))
    (small_bound ha ha')
  apply (h₁.trans h₂).trans_eq
  rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,
    Real.log_mul hp.ne' (by positivity),Real.log_pow]
  ring

end Planar.Z8J
