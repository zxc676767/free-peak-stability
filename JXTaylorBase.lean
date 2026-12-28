import CapSign
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


open Asymptotics
open Cap (harmonicB harmonicA)

/-- Integrating an error whose derivative is x^n times a differentiable
function vanishing at zero gains two orders of vanishing. -/
theorem mv_bound {F G : ℝ → ℝ} (hF : F 0 = 0) (hG : G 0 = 0)
    (hg : DifferentiableAt ℝ G 0)
    (hd : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt F (x^n * G x) x) :
    F =O[𝓝[>] (0:ℝ)] (fun x => x^(n+2)) := by
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp hg.isBigO_sub
  simp only [hG,sub_zero] at hb
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp (hd.and hb)
  apply IsBigO.of_bound C
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with x hx hxd
  change 0 < x at hx
  have he (t : ℝ) (ht : t ∈ Icc 0 x) := hh (y:=t) (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt hxd)
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope F (fun t => t^n * G t) hx
    (fun t ht => (he t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (he t (Ioo_subset_Icc_self ht)).1)
  rw [hF,sub_zero,sub_zero,eq_div_iff hx.ne'] at heq
  rw [← heq,norm_mul,norm_mul,norm_pow,norm_pow,Real.norm_eq_abs x,
    abs_of_pos hx,Real.norm_eq_abs t,abs_of_pos ht.1]
  have hb' : ‖G t‖ ≤ C*x := (he t (Ioo_subset_Icc_self ht)).2.trans (by
    rw [Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_mul_of_nonneg_left ht.2.le hC.le)
  calc
    _ ≤ x^n * (C*x) * x := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2.le _) hb'
        (norm_nonneg _) (pow_nonneg hx.le _)) hx.le
    _ = _ := by ring

theorem harmonic_bounded (hp : -1 < a) (n : ℕ) :
    harmonicB n a ≤ (1/(a+1))^2 + 1/(a+1) := by
  have hpos : 0 < a+1 := by linarith
  have hh (m : ℕ) :
      harmonicB (m+1) a + 1/(a+(m+1:ℝ)) ≤ (1/(a+1))^2 + 1/(a+1) := by
    induction m with
    | zero => simp [harmonicB]
    | succ m ih =>
      have hp₁ := Cap.cap_factor_pos hp m
      have h : (1/(a+(m+1:ℝ)+1))^2 + 1/(a+(m+1:ℝ)+1) ≤ 1/(a+(m+1:ℝ)) := by
        generalize a+(m+1:ℝ) = z at *
        have hp₂ : 0 < z+1 := by positivity
        rw [div_pow,one_pow,div_add_div _ _]
        · rw [div_le_div_iff₀ (by positivity) hp₁]
          nlinarith
        · positivity
        · positivity
      have he : harmonicB (m+1+1) a = harmonicB (m+1) a + (1/(a+(m+1:ℝ)+1))^2 := by
        rw [harmonicB,Finset.sum_range_succ,harmonicB,Nat.cast_succ,add_assoc a]
      rw [he,Nat.cast_succ,← add_assoc a ((m:ℝ)+1) 1]
      linarith only [h,ih]
  cases n with
  | zero => simp [harmonicB]; positivity
  | succ m =>
    exact (le_add_of_nonneg_right (one_div_nonneg.mpr (Cap.cap_factor_pos hp m).le)).trans (hh m)

theorem harmonic_diverges (hp : a ∈ Ioo (-1:ℝ) 0) :
    Tendsto (fun n => harmonicA n a) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (Cap.harmonicA_large hp.1 hp.2 b).mono fun _ h => le_of_lt h

end Planar.JX
