import BBCTrace
import ORIntegral
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBC
open Dimension ND NP NJ OQ ON
variable {m : ℕ} {A B C D K : Set (Space (m+2))} {k : ℝ}
open OP
variable {F : Dir (m+2) → ℝ} {L : ℝ}


def spill (k t : ℝ) := (max (|t|-k/2) 0)^2

theorem spill_bound (hk : 0≤k) (t : ℝ) : ‖spill k t‖ ≤ t^2 := by
  rw [Real.norm_eq_abs,spill,abs_of_nonneg (sq_nonneg _),←sq_abs t]
  have hm : max (|t|-k/2) 0 ≤ |t| :=
    max_le (sub_le_self _ (by positivity)) (abs_nonneg _)
  exact pow_le_pow_left₀ (le_max_right _ _) hm 2

theorem spill_int (hf : MemLp F 2 (σ (m+2))) (hk : 0≤k) :
    Integrable (fun ω => spill k (F ω)) (σ (m+2)) := by
  have hc : Continuous (spill k) := by unfold spill;fun_prop
  exact (OR.sq_int (good_two hf)).mono'
    (hc.measurable.comp_aemeasurable hf.1.aemeasurable).aestronglyMeasurable
    (Eventually.of_forall fun _ => spill_bound hk _)

def waste (F : Dir (m+2) → ℝ) (k : ℝ) := ∫ ω, spill k (F ω) ∂σ (m+2)

theorem waste_zero (hf : MemLp F 2 (σ (m+2))) :
    Tendsto (waste F) atTop (𝓝 0) := by
  have hl : (∫ _ : Dir (m+2), (0:ℝ) ∂σ (m+2))=0 := integral_zero _ _
  rw [←hl]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => F ω^2)
    ((eventually_ge_atTop 0).mono fun k hk => (spill_int hf hk).1)
    ((eventually_ge_atTop 0).mono fun k hk => Eventually.of_forall fun _ => spill_bound hk _)
    (OR.sq_int (good_two hf)) ?_
  filter_upwards with ω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2*|F ω|)] with k hk
  rw [spill,max_eq_right (by linarith only [hk]),zero_pow (by norm_num : (2:ℕ)≠0)]

theorem scalar_tail (hk : 0<k) (z t : ℝ) :
    k*(max (z-k) 0 + max (-z-k) 0) ≤ 2*(|z-t|^2+spill k t) := by
  have h₁ := le_max_left (|t|-k/2) (0:ℝ)
  have h₂ := le_max_right (|t|-k/2) (0:ℝ)
  have h₃ : |z|-k/2 ≤ |z-t|+max (|t|-k/2) 0 := by
    linarith only [abs_sub_le z t 0,h₁,show |z-0|=|z| by simp,show |t-0|=|t| by simp]
  have he : max (z-k) 0 + max (-z-k) 0=max (|z|-k) 0 := by
    rcases le_total z 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right (by linarith only [h,hk] : z-k≤0),zero_add]
    rw [abs_of_nonneg h,max_eq_right (by linarith only [h,hk] : -z-k≤0),add_zero]
  rw [he,spill]
  rcases le_total (|z|-k) 0 with h|h
  · rw [max_eq_right h,mul_zero];positivity
  rw [max_eq_left h]
  have h₄ := pow_le_pow_left₀ (show 0≤|z|-k/2 by linarith only [h,hk]) h₃ 2
  nlinarith only [h₄,sq_nonneg (|z-t|-max (|t|-k/2) 0),sq_nonneg (|z|-k)]

theorem scalar_clip (hk : 0<k) (z t : ℝ) :
    |max (min z k) (-k)-t|^2 ≤ 2*(|z-t|^2+spill k t) := by
  have h₁ := le_max_left (|t|-k/2) (0:ℝ)
  have h₂ := le_max_right (|t|-k/2) (0:ℝ)
  have hh : |max (min z k) (-k)-t| ≤ |z-t|+max (|t|-k/2) 0 := by
    rcases le_total z k with h|h
    · rw [min_eq_left h]
      rcases le_total z (-k) with h'|h'
      · rw [max_eq_right h']
        exact abs_le.mpr ⟨by linarith only [le_abs_self (z-t),neg_le_abs (z-t),h₂,h'],
          by linarith only [h₁,neg_le_abs t,abs_nonneg (z-t),hk]⟩
      rw [max_eq_left h']
      exact le_add_of_nonneg_right h₂
    rw [min_eq_right h,max_eq_left (by linarith only [hk])]
    exact abs_le.mpr ⟨by linarith only [h₁,le_abs_self t,abs_nonneg (z-t),hk],
      by linarith only [le_abs_self (z-t),h,h₂]⟩
  unfold spill
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hh 2,sq_nonneg (|z-t|-max (|t|-k/2) 0)]

end Planar.BBC